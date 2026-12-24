"""Reads Lean sources without Lean, for the other scripts: comments, declarations, end of a statement."""
import re

START = re.compile(
    r"^(?:/--|/-!|@\[|(?:(?:private|protected|public|noncomputable|nonrec|local|scoped|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|section|end|namespace|variable|open|"
    r"attribute|omit|include|set_option|universe|notation3?|infix[lr]?|prefix|postfix|macro|syntax|elab|"
    r"example|run_cmd|deriving|mutual|initialize|alias|export|import)\b|#)", re.M)
DECL = re.compile(
    r"^(?P<mods>(?:@\[[^\]]*\]\s*|(?:private|protected|public|noncomputable|nonrec|unsafe|partial)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|structure|class inductive|class|instance|inductive)\b"
    r"(?:[ \n]+(?:\(priority[^)]*\)\s*)?(?P<name>[^\s:(\[{⦃]+))?", re.M)


def blank(text):
    """The text with comments and strings replaced by spaces: every position stays the same."""
    out, i, n = list(text), 0, len(text)

    def wipe(a, b):
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "
    while i < n:
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j): depth, j = depth + 1, j + 2
                elif text.startswith("-/", j): depth, j = depth - 1, j + 2
                else: j += 1
            wipe(i, j); i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            wipe(i, j); i = j
        elif text.startswith("'\"'", i):
            wipe(i, i + 3); i += 3
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            wipe(i + 1, j); i = j + 1
        else:
            i += 1
    return "".join(out)


TOKEN = re.compile(r"[(\[{⟨⦃]|[)\]}⟩⦄]|:=|(?<![\w.'])(?:letI?|haveI?|let_fun|where)(?![\w'])|^\s*\|(?=[^\n]*=>)|^\s+\|(?!\|)", re.M)


def statement_end(code, start=0):
    """Where the statement that begins at `start` ends: the position of the first `:=`, `where` or `| … =>`
    that is not inside brackets and does not belong to a `let`, `letI`, `have` or `haveI` of the statement.
    `code` has no comments (`blank`). `None` if there is no end."""
    depth = pending = 0
    for m in TOKEN.finditer(code, start):
        t = m[0].strip()
        if t in "([{⟨⦃": depth += 1
        elif t in ")]}⟩⦄": depth -= 1
        elif depth: continue
        elif t == ":=":
            if not pending: return m.start()
            pending -= 1
        elif t == "where" or t == "|":
            # A line can also begin with an absolute value: a case has `=>` in its line.
            if t == "where" or "=>" in code[m.start():].lstrip("\n").split("\n")[0]: return m.start()
        else: pending += 1
    return None


def declarations(text):
    """The declarations of a file: dictionaries with `name` (with its namespaces), `kind`, `private`, `line`,
    `lines`, `statement` and `body` (without comments and with single spaces)."""
    code = blank(text)
    starts = [m.start() for m in START.finditer(code)] + [len(code)]
    out, spaces = [], []
    norm = lambda s: " ".join(s.split())
    done = 0
    for a, b in zip(starts, starts[1:]):
        if a < done:
            continue
        head = code[a:b]
        if m := re.match(r"(?:@\[expose\] |public |noncomputable )*(section|namespace|end)\b[ ]*(\S*)", head):
            if m[1] == "end":
                # `end A.B` closes one namespace with two components
                if spaces: spaces.pop()
            else:
                spaces.append(m[2] if m[1] == "namespace" else None)
            continue
        if re.match(r"mutual\b", head):
            spaces.append(None)
            continue
        m = DECL.match(code, a)
        if not m:
            continue
        # An attribute in a line of its own is a start too: the declaration ends at the next start after its name.
        b = next(s for s in starts if s >= m.end() or s == len(code))
        done = b
        chunk = code[m.start():b]
        cut = statement_end(code[:b], m.end())
        whole = m["kind"] in ("structure", "class", "inductive", "class inductive")
        end = b if cut is None or whole else cut
        name = m["name"]
        ns = ".".join(s for s in spaces if s)
        if name is None:
            name = "instance " + norm(code[m.end():end])
        full = name.removeprefix("_root_.") if name.startswith("_root_.") else f"{ns}.{name}" if ns else name
        first = text.count("\n", 0, a) + 1
        out.append({"name": full, "kind": m["kind"], "private": bool(re.search(r"\bprivate\b", m["mods"])),
                    "line": first, "lines": chunk.rstrip().count("\n") + 1,
                    "statement": norm(code[m.start():end]), "body": norm(code[end:b])})
    return out
