#!/usr/bin/env python3
"""Build the LaTeX and HTML versions of zeta_lis_writeup.md.

The Markdown source uses a small subset: '#'/'##' headings, paragraphs, '-' and '1.' lists
(nested by indentation), pipe tables, fenced code blocks, $...$ and $$...$$ math (TeX),
**bold**, *italic* and `code`.

  python3 build.py            -> zeta_lis_writeup.tex and zeta_lis_writeup.html
The HTML is printed to PDF with a headless browser (see render_pdf.js).
"""
import html
import re
import sys

SRC = 'zeta_lis_writeup.md'

# --------------------------------------------------------------------------------------------
# Block parser
# --------------------------------------------------------------------------------------------
LIST_RE = re.compile(r'^(\s*)(-|\d+\.)\s+(.*)$')


def parse_blocks(lines):
    blocks = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if not line.strip():
            i += 1
            continue
        if line.startswith('```'):
            j = i + 1
            code = []
            while j < n and not lines[j].startswith('```'):
                code.append(lines[j])
                j += 1
            blocks.append(('code', '\n'.join(code)))
            i = j + 1
            continue
        if line.startswith('#'):
            level = len(line) - len(line.lstrip('#'))
            blocks.append(('h', level, line[level:].strip()))
            i += 1
            continue
        if line.startswith('$$'):
            buf = line
            j = i
            while not (buf.rstrip().endswith('$$') and len(buf.strip()) > 2):
                j += 1
                buf += '\n' + lines[j]
            blocks.append(('display', buf.strip()[2:-2].strip()))
            i = j + 1
            continue
        if line.startswith('|'):
            rows = []
            while i < n and lines[i].startswith('|'):
                cells = [c.strip() for c in lines[i].strip().strip('|').split('|')]
                rows.append(cells)
                i += 1
            rows = [r for r in rows if not all(re.fullmatch(r':?-{3,}:?', c) for c in r)]
            blocks.append(('table', rows))
            continue
        if LIST_RE.match(line):
            items = []  # (indent, kind, text)
            while i < n and lines[i].strip():
                m = LIST_RE.match(lines[i])
                if m:
                    kind = 'ul' if m.group(2) == '-' else 'ol'
                    items.append([len(m.group(1)), kind, m.group(3)])
                else:
                    items[-1][2] += ' ' + lines[i].strip()
                i += 1
            blocks.append(('list', items))
            continue
        para = [line.strip()]
        i += 1
        while i < n and lines[i].strip() and not lines[i].startswith(('#', '$$', '|', '```')) \
                and not LIST_RE.match(lines[i]):
            para.append(lines[i].strip())
            i += 1
        blocks.append(('p', ' '.join(para)))
    return blocks


def list_tree(items):
    """Turn flat (indent, kind, text) items into a nested tree."""
    root = {'kind': items[0][1], 'items': []}
    stack = [(items[0][0], root)]
    for indent, kind, text in items:
        while indent < stack[-1][0] and len(stack) > 1:
            stack.pop()
        if indent > stack[-1][0]:
            parent_item = stack[-1][1]['items'][-1]
            sub = {'kind': kind, 'items': []}
            parent_item['children'].append(sub)
            stack.append((indent, sub))
        stack[-1][1]['items'].append({'text': text, 'children': []})
    return root


# --------------------------------------------------------------------------------------------
# Inline handling shared by both back ends
# --------------------------------------------------------------------------------------------
MATH_INLINE = re.compile(r'(?<!\\)\$(.+?)(?<!\\)\$')
CODE_INLINE = re.compile(r'`([^`]+)`')


def inline(text, esc, math, code, bold, ital, quotes):
    holders = []

    def hold(s):
        holders.append(s)
        return '\x00%d\x00' % (len(holders) - 1)

    text = CODE_INLINE.sub(lambda m: hold(code(m.group(1))), text)
    text = MATH_INLINE.sub(lambda m: hold(math(m.group(1))), text)
    text = esc(text)
    text = re.sub(r'\*\*(.+?)\*\*', lambda m: bold(m.group(1)), text)
    text = re.sub(r'(?<![\*\w])\*(?!\s)(.+?)(?<!\s)\*(?![\*\w])', lambda m: ital(m.group(1)), text)
    text = quotes(text)
    return re.sub('\x00(\\d+)\x00', lambda m: holders[int(m.group(1))], text)


# --------------------------------------------------------------------------------------------
# LaTeX back end
# --------------------------------------------------------------------------------------------
def tex_esc(s):
    out = []
    for ch in s:
        if ch == '\x00':
            out.append(ch)
        elif ch in '&%#_{}':
            out.append('\\' + ch)
        elif ch == '~':
            out.append('\\textasciitilde{}')
        elif ch == '^':
            out.append('\\textasciicircum{}')
        elif ch == '\\':
            out.append('\\textbackslash{}')
        else:
            out.append(ch)
    return ''.join(out)


def tex_inline(text):
    return inline(
        text,
        esc=tex_esc,
        math=lambda m: '$' + m + '$',
        code=lambda c: '\\texttt{' + tex_esc(c) + '}',
        bold=lambda b: '\\textbf{' + b + '}',
        ital=lambda t: '\\emph{' + t + '}',
        quotes=lambda t: re.sub(r'"([^"\x00]*)"', r"``\1''", t),
    )


def tex_list(tree, depth=0):
    env = 'itemize' if tree['kind'] == 'ul' else 'enumerate'
    out = ['\\begin{%s}' % env]
    for it in tree['items']:
        out.append('\\item ' + tex_inline(it['text']))
        for ch in it['children']:
            out.append(tex_list(ch, depth + 1))
    out.append('\\end{%s}' % env)
    return '\n'.join(out)


TEX_PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\usepackage[margin=1in]{geometry}
\usepackage{array}
\usepackage[hidelinks]{hyperref}
\setlength{\parskip}{4pt}
\setlength{\parindent}{0pt}
\begin{document}
"""


def to_tex(blocks):
    out = [TEX_PREAMBLE]
    in_refs = False
    for b in blocks:
        kind = b[0]
        if kind == 'h':
            level, title = b[1], b[2]
            if level == 1:
                out.append('\\begin{center}{\\LARGE\\bfseries ' + tex_inline(title) + '\\par}\\end{center}')
            elif title == 'References':
                in_refs = True
            else:
                out.append('\\section*{' + tex_inline(title) + '}')
        elif kind == 'p':
            text = b[1]
            if text.startswith('*') and text.endswith('*') and not text.startswith('**'):
                out.append('\\begin{center}' + tex_inline(text) + '\\end{center}')
            else:
                out.append(tex_inline(text) + '\n')
        elif kind == 'display':
            out.append('\\[\n' + b[1] + '\n\\]')
        elif kind == 'list':
            if in_refs:
                out.append('\\begin{thebibliography}{Stu1}')
                for indent, k, text in b[1]:
                    m = re.match(r'\[([^\]]+)\]\s*(.*)', text)
                    key, rest = m.group(1), m.group(2)
                    out.append('\\bibitem[%s]{%s} %s' % (key, key, tex_inline(rest)))
                out.append('\\end{thebibliography}')
            else:
                out.append(tex_list(list_tree(b[1])))
        elif kind == 'table':
            rows = b[1]
            ncol = len(rows[0])
            widths = {4: ['0.31', '0.25', '0.12', '0.22']}.get(ncol, ['%.2f' % (0.9 / ncol)] * ncol)
            spec = '|' + '|'.join('>{\\raggedright\\arraybackslash}p{%s\\textwidth}' % w for w in widths) + '|'
            out.append('\\begin{center}\\small\n\\begin{tabular}{%s}\n\\hline' % spec)
            for r, row in enumerate(rows):
                cells = [tex_inline(c) for c in row]
                if r == 0:
                    cells = ['\\textbf{' + c + '}' for c in cells]
                out.append(' & '.join(cells) + ' \\\\ \\hline')
            out.append('\\end{tabular}\n\\end{center}')
        elif kind == 'code':
            out.append('\\begin{verbatim}\n' + b[1] + '\n\\end{verbatim}')
    out.append('\\end{document}\n')
    return '\n'.join(out)


# --------------------------------------------------------------------------------------------
# TeX math -> HTML (for the subset used in the source)
# --------------------------------------------------------------------------------------------
GREEK = {
    'zeta': 'ζ', 'lambda': 'λ', 'mu': 'μ', 'rho': 'ρ', 'delta': 'δ', 'theta': 'θ', 'alpha': 'α',
    'beta': 'β', 'kappa': 'κ', 'omega': 'ω', 'pi': 'π', 'varepsilon': 'ε', 'sigma': 'σ',
    'tau': 'τ', 'gamma': 'γ', 'Delta': 'Δ', 'Phi': 'Φ', 'Sigma': 'Σ', 'Gamma': 'Γ', 'ell': 'ℓ',
    'varphi': 'φ', 'Psi': 'Ψ', 'chi': 'χ', 'xi': 'ξ', 'iota': 'ι',
}
BB = {'Z': 'ℤ', 'N': 'ℕ', 'R': 'ℝ', 'C': 'ℂ', 'Q': 'ℚ'}
FUNCS = {'max', 'min', 'dim', 'det', 'deg', 'log', 'ker', 'exp', 'gcd'}
ACCENT = {'hat': '\u0302', 'bar': '\u0304', 'tilde': '\u0303'}

# glyphs that the only available font lacks: drawn as inline SVG (viewBox width, inner markup)
S = 'fill="none" stroke="currentColor" stroke-width="7" stroke-linecap="round" stroke-linejoin="round"'
SVG = {
    'le': (80, '<path %s d="M68 12 L12 38 L68 64 M12 86 L68 86"/>'),
    'ge': (80, '<path %s d="M12 12 L68 38 L12 64 M12 86 L68 86"/>'),
    'ne': (80, '<path %s d="M10 38 H70 M10 62 H70 M56 12 L24 88"/>'),
    'in': (80, '<path %s d="M68 20 H46 A30 30 0 0 0 46 80 H68 M16 50 H64"/>'),
    'notin': (80, '<path %s d="M68 20 H46 A30 30 0 0 0 46 80 H68 M16 50 H64 M58 6 L28 94"/>'),
    'subseteq': (80, '<path %s d="M68 10 H44 A25 25 0 0 0 44 60 H68 M14 84 H68"/>'),
    'supseteq': (80, '<path %s d="M12 10 H36 A25 25 0 0 1 36 60 H12 M12 84 H66"/>'),
    'cup': (80, '<path %s d="M14 16 V52 A26 26 0 0 0 66 52 V16"/>'),
    'emptyset': (80, '<circle %s cx="40" cy="50" r="27"/><path %s d="M18 88 L62 12"/>'),
    'cong': (80, '<path %s d="M10 30 C 20 16, 32 16, 40 30 S 60 44, 70 30 M10 58 H70 M10 80 H70"/>'),
    'equiv': (80, '<path %s d="M10 28 H70 M10 50 H70 M10 72 H70"/>'),
    'iff': (170, '<path %s d="M32 38 H138 M32 62 H138 M50 18 L14 50 L50 82 M120 18 L156 50 L120 82"/>'),
    'to': (110, '<path %s d="M10 50 H98 M74 28 L100 50 L74 72"/>'),
    'mapsto': (110, '<path %s d="M12 30 V70 M12 50 H98 M74 28 L100 50 L74 72"/>'),
    'circ': (60, '<circle %s cx="30" cy="50" r="14"/>'),
    'otimes': (90, '<circle %s cx="45" cy="50" r="34"/><path %s d="M21 26 L69 74 M69 26 L21 74"/>'),
    'bigoplus': (100, '<circle %s cx="50" cy="50" r="44"/><path %s d="M6 50 H94 M50 6 V94"/>'),
    'vdash': (80, '<path %s d="M14 12 V88 M14 50 H68"/>'),
    'succ': (80, '<path %s d="M12 12 C 42 18, 60 36, 68 50 C 60 64, 42 82, 12 88"/>'),
    'square': (80, '<path %s d="M14 24 H62 V72 H14 Z"/>'),
}
REL = {'le', 'ge', 'ne', 'in', 'notin', 'subseteq', 'supseteq', 'cong', 'equiv', 'iff', 'to',
       'mapsto', 'succ', 'vdash'}
BIN = {'cup', 'circ', 'otimes', 'times', 'pm', 'cdot'}


def svg(name, big=False):
    w, inner = SVG[name]
    inner = inner.replace('%s', S)
    cls = 'mg big' if big else 'mg'
    return ('<svg class="%s" viewBox="0 0 %d 100" style="width:%.3fem">%s</svg>'
            % (cls, w, (1.15 if big else 0.78) * w / 100.0, inner))


def tokenize(s):
    toks = []
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == '\\':
            j = i + 1
            if j < len(s) and s[j].isalpha():
                while j < len(s) and s[j].isalpha():
                    j += 1
                toks.append(('cmd', s[i + 1:j]))
                while j < len(s) and s[j] == ' ':   # TeX skips spaces after a control word
                    j += 1
                i = j
            else:
                toks.append(('cmd', s[j]))
                i = j + 1
        elif ch in '{}^_':
            toks.append((ch, ch))
            i += 1
        else:
            toks.append(('ch', ch))
            i += 1
    return toks


class MathHTML:
    def __init__(self, src):
        self.toks = tokenize(src)
        self.pos = 0
        self.tag = None

    def peek(self):
        return self.toks[self.pos] if self.pos < len(self.toks) else None

    def next(self):
        t = self.toks[self.pos]
        self.pos += 1
        return t

    def group(self, upright=False):
        """parse until matching '}' (opening brace already consumed)."""
        out = []
        while True:
            t = self.peek()
            if t is None:
                break
            if t[0] == '}':
                self.pos += 1
                break
            out.append(self.atom_with_scripts(upright))
        return ''.join(out)

    def raw_group(self):
        """return raw text of a {...} argument."""
        assert self.next()[0] == '{'
        depth = 1
        buf = []
        while True:
            t = self.next()
            if t[0] == '{':
                depth += 1
            elif t[0] == '}':
                depth -= 1
                if depth == 0:
                    break
            buf.append(t[1] if t[0] != 'cmd' else '\\' + t[1])
        return ''.join(buf)

    def argument(self, upright=False):
        t = self.peek()
        if t is None:
            return ''
        if t[0] == '{':
            self.pos += 1
            return self.group(upright)
        return self.atom(upright)

    def atom_with_scripts(self, upright=False):
        base = self.atom(upright)
        sub = sup = None
        while True:
            t = self.peek()
            if t and t[0] == '_' and sub is None:
                self.pos += 1
                sub = self.argument(upright)
            elif t and t[0] == '^' and sup is None:
                self.pos += 1
                sup = self.argument(upright)
            else:
                break
        if sub is not None and sup is not None:
            return base + '<span class="ss"><span class="sp">%s</span><span class="sb">%s</span></span>' % (sup, sub)
        if sub is not None:
            return base + '<sub>%s</sub>' % sub
        if sup is not None:
            return base + '<sup>%s</sup>' % sup
        return base

    def atom(self, upright=False):
        t = self.next()
        kind, val = t
        if kind == '{':
            return self.group(upright)
        if kind == 'ch':
            return self.char(val, upright)
        if kind in '^_':
            return ''
        # commands
        c = val
        if c in GREEK:
            return GREEK[c]
        if c in SVG and c not in ('bigoplus',):
            g = svg(c)
            if c in REL:
                return '<span class="rel">%s</span>' % g
            if c in BIN:
                return '<span class="bin">%s</span>' % g
            return g
        if c == 'bigoplus':
            return '<span class="op">%s</span>' % svg('bigoplus', big=True)
        if c == 'sum':
            return '<span class="op">Σ</span>'
        if c == 'prod':
            return '<span class="op">Π</span>'
        if c == 'times':
            return '<span class="bin">×</span>'
        if c == 'pm':
            return '<span class="bin">±</span>'
        if c == 'cdot':
            return '<span class="bin">·</span>'
        if c in ('dots', 'ldots'):
            return '…'
        if c == 'cdots':
            return '<span class="cdots">···</span>'
        if c in FUNCS:
            return '<span class="fn">%s</span>' % c
        if c == 'bmod':
            return '<span class="fn bmod">mod</span>'
        if c == 'pmod':
            return '<span class="pmod">(mod %s)</span>' % self.argument()
        if c == 'text':
            return '<span class="up">%s</span>' % html.escape(self.raw_group())
        if c in ('mathrm', 'operatorname', 'mathfrak'):
            return '<span class="up">%s</span>' % self.argument(upright=True)
        if c == 'mathbb':
            arg = self.raw_group()
            return ''.join(BB.get(ch, ch) for ch in arg)
        if c in ACCENT:
            arg = self.argument(upright)
            # put the combining mark right after the (first) letter
            m = re.match(r'^(<i>)?([^<])(</i>)?(.*)$', arg, flags=re.S)
            if not m:
                raise ValueError('accent on unsupported argument: %r' % arg)
            return (m.group(1) or '') + m.group(2) + ACCENT[c] + (m.group(3) or '') + m.group(4)
        if c in ('frac', 'tfrac', 'binom'):
            num = self.argument(upright)
            den = self.argument(upright)
            cls = 'frac' + (' small' if c == 'tfrac' else '') + (' nobar' if c == 'binom' else '')
            f = '<span class="%s"><span class="num">%s</span><span class="den">%s</span></span>' % (cls, num, den)
            if c == 'binom':
                return '<span class="binom">(%s)</span>' % f
            return f
        if c in ('bigl', 'bigr', 'Bigl', 'Bigr', 'left', 'right', 'big', 'Big'):
            d = self.next()
            ch = d[1] if d[0] != 'cmd' else {'{': '{', '}': '}'}.get(d[1], '')
            return '<span class="bigdel">%s</span>' % html.escape(ch)
        if c == 'tag':
            self.tag = self.raw_group()
            return ''
        if c == ',':
            return '\u2009'
        if c == ';':
            return '\u2005'
        if c == ':':
            return '\u2005'
        if c == '!':
            return ''
        if c == ' ':
            return ' '
        if c == 'quad':
            return '\u2003'
        if c == 'qquad':
            return '\u2003\u2003'
        if c in '{}#%&_':
            return html.escape(c)
        raise ValueError('unknown TeX command \\' + c)

    def char(self, ch, upright):
        if ch.isalpha() and ch.isascii():
            return ch if upright else '<i>%s</i>' % ch
        if ch == '-':
            return '-' if upright else '<span class="bin">−</span>'
        if ch == '+':
            return '<span class="bin">+</span>'
        if ch in '=<>':
            return '<span class="rel">%s</span>' % html.escape(ch)
        if ch == ':':
            nxt = self.peek()
            if nxt == ('ch', '='):
                self.pos += 1
                return '<span class="rel">:=</span>'
            return '<span class="rel">:</span>'
        if ch == "'":
            return '′'
        if ch == ' ':
            return ''
        if ch == '~':
            return '\u00a0'
        return html.escape(ch)

    def render(self):
        out = []
        while self.peek() is not None:
            out.append(self.atom_with_scripts())
        return ''.join(out)


def math_html(src, display=False):
    m = MathHTML(src)
    body = m.render()
    if display:
        tag = '<span class="tag">(%s)</span>' % m.tag if m.tag else ''
        return '<div class="display"><span class="m dm">%s</span>%s</div>' % (body, tag)
    return '<span class="m">%s</span>' % body


def html_inline(text):
    return inline(
        text,
        esc=lambda s: html.escape(s, quote=False),
        math=lambda m: math_html(m),
        code=lambda c: '<code>%s</code>' % html.escape(c),
        bold=lambda b: '<b>%s</b>' % b,
        ital=lambda t: '<em>%s</em>' % t,
        quotes=lambda t: re.sub(r'"([^"\x00]*)"', '\u201c\\1\u201d', t),
    )


def html_list(tree):
    tag = 'ul' if tree['kind'] == 'ul' else 'ol'
    out = ['<%s>' % tag]
    for it in tree['items']:
        out.append('<li>' + html_inline(it['text']))
        for ch in it['children']:
            out.append(html_list(ch))
        out.append('</li>')
    out.append('</%s>' % tag)
    return '\n'.join(out)


CSS = r"""
@font-face { font-family: 'Body'; src: url('fonts/NotoSans.ttf'); font-weight: 100 900; font-style: normal; }
@font-face { font-family: 'Body'; src: url('fonts/NotoSans-Italic.ttf'); font-weight: 100 900; font-style: italic; }
@font-face { font-family: 'Mono'; src: url('fonts/SourceCodePro-Regular.ttf'); }
@page { size: A4; margin: 20mm 19mm 20mm 19mm; }
html { font-family: 'Body', sans-serif; font-size: 10pt; line-height: 1.45; color: #111; }
body { margin: 0; }
h1 { font-size: 17pt; line-height: 1.25; text-align: center; margin: 0 0 6pt 0; font-weight: 700; }
p.subtitle { text-align: center; margin: 0 0 14pt 0; }
h2 { font-size: 12.5pt; margin: 16pt 0 6pt 0; padding-bottom: 2pt; border-bottom: 0.6pt solid #888;
     break-after: avoid; font-weight: 700; }
p { margin: 5pt 0; text-align: justify; hyphens: auto; }
ul, ol { margin: 3pt 0; padding-left: 18pt; }
li { margin: 2pt 0; text-align: justify; }
b { font-weight: 700; }
.m i { font-style: italic; }
.m { white-space: nowrap; }
.display { display: flex; justify-content: center; align-items: center; margin: 7pt 0; position: relative;
           break-inside: avoid; }
.display .dm { white-space: nowrap; }
.display .tag { position: absolute; right: 0; }
sub, sup { font-size: 0.72em; line-height: 0; }
sub { vertical-align: -0.3em; }
sup { vertical-align: 0.55em; }
.ss { display: inline-flex; flex-direction: column; vertical-align: -0.45em; font-size: 0.72em;
      line-height: 1.05; margin-left: 0.04em; }
.ss .sp, .ss .sb { display: block; }
.frac { display: inline-flex; flex-direction: column; vertical-align: middle; text-align: center;
        margin: 0 0.12em; }
.frac > span { display: block; padding: 0 0.15em; line-height: 1.2; }
.frac > .num { border-bottom: 0.6pt solid currentColor; }
.frac.nobar > .num { border-bottom: none; }
.frac.small { font-size: 0.8em; }
.binom { white-space: nowrap; }
.mg { display: inline-block; height: 0.78em; vertical-align: -0.1em; overflow: visible; }
.mg.big { height: 1.15em; vertical-align: -0.25em; }
.rel { margin: 0 0.24em; }
.bin { margin: 0 0.17em; }
sub .rel, sup .rel, sub .bin, sup .bin, .ss .rel, .ss .bin { margin: 0 0.05em; }
.op { font-size: 1.15em; margin-right: 0.05em; }
.dm .op { font-size: 1.35em; }
.fn { margin: 0 0.15em 0 0.12em; }
.bmod { margin: 0 0.3em; }
.pmod { margin-left: 0.4em; }
.cdots { letter-spacing: 0.08em; }

.bigdel { font-size: 1.15em; }
table { border-collapse: collapse; width: 100%; font-size: 8.6pt; margin: 6pt 0; break-inside: avoid; }
th, td { border: 0.6pt solid #999; padding: 3pt 4pt; vertical-align: top; text-align: left; }
th { background: #f0f0f0; }
pre { font-family: 'Mono', monospace; font-size: 8.2pt; line-height: 1.35; background: #f6f6f6;
      border: 0.6pt solid #ddd; padding: 6pt 8pt; white-space: pre-wrap; break-inside: avoid; }
code { font-family: 'Mono', monospace; font-size: 0.92em; }
ul.refs { list-style: none; padding-left: 0; }
ul.refs li { margin: 3pt 0; padding-left: 2.6em; text-indent: -2.6em; text-align: left; }
"""


def to_html(blocks):
    out = ['<!DOCTYPE html><html lang="en"><head><meta charset="utf-8">',
           '<title>A rotation-invariant statistic equidistributed with LIS</title>',
           '<style>%s</style></head><body>' % CSS]
    in_refs = False
    for b in blocks:
        kind = b[0]
        if kind == 'h':
            level, title = b[1], b[2]
            if level == 1:
                out.append('<h1>%s</h1>' % html_inline(title))
            else:
                in_refs = title == 'References'
                out.append('<h2>%s</h2>' % html_inline(title))
        elif kind == 'p':
            text = b[1]
            if text.startswith('*') and text.endswith('*') and not text.startswith('**'):
                out.append('<p class="subtitle">%s</p>' % html_inline(text))
            else:
                out.append('<p>%s</p>' % html_inline(text))
        elif kind == 'display':
            out.append(math_html(b[1], display=True))
        elif kind == 'list':
            if in_refs:
                out.append('<ul class="refs">' + ''.join('<li>%s</li>' % html_inline(t) for _, _, t in b[1]) + '</ul>')
            else:
                out.append(html_list(list_tree(b[1])))
        elif kind == 'table':
            rows = b[1]
            t = ['<table>']
            for r, row in enumerate(rows):
                cell = 'th' if r == 0 else 'td'
                t.append('<tr>' + ''.join('<%s>%s</%s>' % (cell, html_inline(c), cell) for c in row) + '</tr>')
            t.append('</table>')
            out.append('\n'.join(t))
        elif kind == 'code':
            out.append('<pre><code>%s</code></pre>' % html.escape(b[1]))
    out.append('</body></html>')
    return '\n'.join(out)


# --------------------------------------------------------------------------------------------
# Sanity checks on the generated LaTeX
# --------------------------------------------------------------------------------------------
def check_tex(tex):
    problems = []
    body = re.sub(r'\\begin\{verbatim\}.*?\\end\{verbatim\}', '', tex, flags=re.S)
    depth = 0
    for k, ch in enumerate(body):
        if ch in '{}' and (k == 0 or body[k - 1] != '\\'):
            depth += 1 if ch == '{' else -1
            if depth < 0:
                problems.append('unbalanced } near: ' + body[max(0, k - 60):k + 20].replace('\n', ' '))
                depth = 0
    if depth:
        problems.append('unbalanced braces, depth %d at end' % depth)
    envs = []
    for m in re.finditer(r'\\(begin|end)\{([^}]+)\}', body):
        if m.group(1) == 'begin':
            envs.append(m.group(2))
        else:
            if not envs or envs[-1] != m.group(2):
                problems.append('environment mismatch at \\end{%s}' % m.group(2))
            else:
                envs.pop()
    if envs:
        problems.append('unclosed environments: %s' % envs)
    # math delimiters: count unescaped $ outside verbatim
    dollars = len(re.findall(r'(?<!\\)\$', body))
    if dollars % 2:
        problems.append('odd number of $ signs')
    # text-mode specials outside math
    nomath = re.sub(r'(?<!\\)\$.*?(?<!\\)\$', '', body, flags=re.S)
    nomath = re.sub(r'\\\[.*?\\\]', '', nomath, flags=re.S)
    for ch in '_^':
        for m in re.finditer(r'(?<!\\)' + re.escape(ch), nomath):
            ctx = nomath[max(0, m.start() - 30):m.start() + 30].replace('\n', ' ')
            if 'textasciicircum' not in ctx:
                problems.append('unescaped %s in text: ...%s...' % (ch, ctx))
    return problems


def main():
    lines = open(SRC, encoding='utf-8').read().splitlines()
    blocks = parse_blocks(lines)
    tex = to_tex(blocks)
    open('zeta_lis_writeup.tex', 'w', encoding='utf-8').write(tex)
    probs = check_tex(tex)
    print('LaTeX checks:', 'OK' if not probs else '')
    for p in probs:
        print('  ', p)
    page = to_html(blocks)
    open('zeta_lis_writeup.html', 'w', encoding='utf-8').write(page)
    print('blocks:', len(blocks), ' tex chars:', len(tex), ' html chars:', len(page))
    return 1 if probs else 0


if __name__ == '__main__':
    sys.exit(main())
