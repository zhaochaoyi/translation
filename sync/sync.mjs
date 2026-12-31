import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
// src/core/latex.ts
const GROUP_CMDS = /* @__PURE__ */ new Set([
	"emph",
	"textbf",
	"textit",
	"textsf",
	"textrm",
	"texttt",
	"underline",
	"footnote",
	"mbox",
	"text"
]);
const REF_CMDS = /* @__PURE__ */ new Set([
	"ref",
	"eqref",
	"pageref"
]);
const ARG_ATOMS = /* @__PURE__ */ new Set([
	"label",
	"url",
	"cite",
	"hspace",
	"vspace",
	"index",
	"hspace*",
	"vspace*"
]);
const SPACE_CMDS = {
	quad: " ",
	qquad: "  ",
	",": " ",
	";": " ",
	":": " ",
	"!": "",
	" ": " ",
	par: "",
	medskip: "",
	smallskip: "",
	bigskip: "",
	noindent: "",
	centering: "",
	raggedleft: "",
	raggedright: "",
	itshape: "",
	upshape: "",
	bfseries: "",
	small: "",
	footnotesize: "",
	normalsize: "",
	"/": "",
	newline: "\n",
	"\\": "\n"
};
const CHAR_CMDS = {
	"%": "%",
	"&": "&",
	"#": "#",
	_: "_",
	$: "$",
	"{": "{",
	"}": "}",
	ldots: "…",
	dots: "…",
	textbackslash: "\\",
	textasciitilde: "~",
	S: "§",
	P: "¶",
	pounds: "£",
	copyright: "©",
	textendash: "–",
	textemdash: "—",
	TeX: "TeX",
	LaTeX: "LaTeX"
};
const KNOWN_CMDS = /* @__PURE__ */ new Set([
	...GROUP_CMDS,
	...REF_CMDS,
	...ARG_ATOMS,
	...Object.keys(SPACE_CMDS),
	...Object.keys(CHAR_CMDS),
	"DA"
]);
/** s[i] 必须是 '{'（或 '['）。返回匹配的右括号之后的位置；不匹配返回 -1。 */
function matchBrace(s, i) {
	const open = s[i], close = open === "[" ? "]" : "}";
	let d = 0;
	for (let k = i; k < s.length; k++) {
		const c = s[k];
		if (c === "\\") {
			k++;
			continue;
		}
		if (c === open) d++;
		else if (c === close && --d === 0) return k + 1;
	}
	return -1;
}
/** 从 s[i]（'$'、'\(' 或 '\['）开始，返回公式结束后的位置；未闭合返回 -1。 */
function mathEnd(s, i) {
	if (s[i] === "$") {
		const dbl = s[i + 1] === "$";
		for (let k = i + (dbl ? 2 : 1); k < s.length; k++) {
			if (s[k] === "\\") {
				k++;
				continue;
			}
			if (s[k] === "$") return dbl ? s[k + 1] === "$" ? k + 2 : -1 : k + 1;
			if (s[k] === "\n" && /^\n[ \t]*\n/.test(s.slice(k, k + 80))) return -1;
		}
		return -1;
	}
	const close = s[i + 1] === "[" ? "]" : ")";
	for (let k = i + 2; k < s.length - 1; k++) {
		if (s[k] !== "\\") continue;
		if (s[k + 1] === close) return k + 2;
		k++;
	}
	return -1;
}
/** 匹配 \begin{env}…\end{env}（可嵌套同名环境），i 指向 \begin。 */
function envEnd(s, i, env) {
	const re = new RegExp(`\\\\(begin|end)\\{${env.replace(/\*/g, "\\*")}\\}`, "g");
	re.lastIndex = i;
	let d = 0, m;
	while (m = re.exec(s)) {
		d += m[1] === "begin" ? 1 : -1;
		if (d === 0) return m.index + m[0].length;
	}
	return -1;
}
/** 从行间公式中取出 \tag 与 \label，得到可以直接交给 KaTeX 的内容。 */
function splitDisplay(inner) {
	let tag = null, label = null;
	for (const name of ["tag", "label"]) {
		const re = new RegExp(`\\\\${name}\\*?\\{`);
		for (let guard = 0; guard < 20; guard++) {
			const m = re.exec(inner);
			if (!m) break;
			const b = m.index + m[0].length - 1, e = matchBrace(inner, b);
			if (e < 0) break;
			const v = inner.slice(b + 1, e - 1);
			if (name === "tag") tag = tag === null ? v : `${tag}, ${v}`;
			else label = label ?? v;
			inner = inner.slice(0, m.index) + inner.slice(e);
		}
	}
	return {
		tex: inner.trim(),
		tag,
		label
	};
}
/** eq:6.2.1 → 6.2.1 */
const labelNumber = (l) => l.replace(/^[a-zA-Z]+:/, "");
function tokenize(s) {
	const out = [];
	const stack = [];
	let i = 0, text = 0;
	const flush = (to) => {
		if (to > text) out.push({
			t: "text",
			s: text,
			e: to
		});
	};
	const push = (tok) => {
		flush(tok.s);
		out.push(tok);
		i = text = tok.e;
	};
	while (i < s.length) {
		const c = s[i];
		if (c === "$") {
			const e = mathEnd(s, i);
			if (e < 0) {
				push({
					t: "bad",
					s: i,
					e: i + 1,
					why: "公式的 $ 没有配对"
				});
				continue;
			}
			if (s[i + 1] === "$" && e - i >= 4) push({
				t: "display",
				s: i,
				e,
				...splitDisplay(s.slice(i + 2, e - 2))
			});
			else push({
				t: "math",
				s: i,
				e,
				tex: s.slice(i + 1, e - 1)
			});
		} else if (c === "\\") {
			const m = /^\\([a-zA-Z]+\*?|[^a-zA-Z])/.exec(s.slice(i, i + 40));
			if (!m) {
				push({
					t: "bad",
					s: i,
					e: i + 1,
					why: "多余的反斜杠"
				});
				continue;
			}
			const cmd = m[1], after = i + m[0].length;
			if (cmd === "[" || cmd === "(") {
				const e = mathEnd(s, i);
				if (e < 0) {
					push({
						t: "bad",
						s: i,
						e: after,
						why: "公式没有闭合"
					});
					continue;
				}
				const inner = s.slice(i + 2, e - 2);
				if (cmd === "(") push({
					t: "math",
					s: i,
					e,
					tex: inner
				});
				else push({
					t: "display",
					s: i,
					e,
					...splitDisplay(inner)
				});
			} else if (cmd === "begin") {
				const mm = /^\\begin\{([a-zA-Z*]+)\}/.exec(s.slice(i, i + 60));
				const e = mm ? envEnd(s, i, mm[1]) : -1;
				if (e < 0) {
					push({
						t: "bad",
						s: i,
						e: after,
						why: "环境没有闭合"
					});
					continue;
				}
				push({
					t: "env",
					s: i,
					e,
					env: mm[1]
				});
			} else if (GROUP_CMDS.has(cmd) && s[after] === "{" && matchBrace(s, after) > 0) {
				stack.push({
					idx: out.length + (i > text ? 1 : 0),
					cmd
				});
				push({
					t: "open",
					s: i,
					e: after + 1,
					cmd,
					pair: -1
				});
			} else if ((REF_CMDS.has(cmd) || ARG_ATOMS.has(cmd)) && s[after] === "{") {
				const e = matchBrace(s, after);
				if (e < 0) {
					push({
						t: "bad",
						s: i,
						e: after,
						why: "括号没有配对"
					});
					continue;
				}
				const arg = s.slice(after + 1, e - 1);
				const show = REF_CMDS.has(cmd) ? labelNumber(arg) : cmd === "url" ? arg : "";
				push({
					t: "atom",
					s: i,
					e,
					cmd,
					arg,
					show
				});
			} else {
				let e = after;
				const known = KNOWN_CMDS.has(cmd);
				if (s.startsWith("{}", e)) e += 2;
				else if (!known) while (s[e] === "{" || s[e] === "[") {
					const x = matchBrace(s, e);
					if (x < 0) break;
					e = x;
				}
				else if (/^[a-zA-Z]/.test(cmd) && s[e] === " ") e++;
				const show = cmd === "DA" ? "DA" : CHAR_CMDS[cmd] ?? SPACE_CMDS[cmd] ?? s.slice(i, e);
				push({
					t: "atom",
					s: i,
					e,
					cmd,
					arg: "",
					show
				});
			}
		} else if (c === "~") push({
			t: "atom",
			s: i,
			e: i + 1,
			cmd: "~",
			arg: "",
			show: "\xA0"
		});
		else if (c === "{") {
			if (s[i + 1] === "}") {
				push({
					t: "atom",
					s: i,
					e: i + 2,
					cmd: "{}",
					arg: "",
					show: ""
				});
				continue;
			}
			if (matchBrace(s, i) < 0) {
				push({
					t: "bad",
					s: i,
					e: i + 1,
					why: "左花括号没有配对"
				});
				continue;
			}
			stack.push({
				idx: out.length + (i > text ? 1 : 0),
				cmd: ""
			});
			push({
				t: "open",
				s: i,
				e: i + 1,
				cmd: "",
				pair: -1
			});
		} else if (c === "}") {
			const o = stack.pop();
			if (!o) {
				push({
					t: "bad",
					s: i,
					e: i + 1,
					why: "右花括号没有配对"
				});
				continue;
			}
			flush(i);
			text = i;
			out[o.idx].pair = out.length;
			push({
				t: "close",
				s: i,
				e: i + 1,
				cmd: o.cmd,
				pair: o.idx
			});
		} else if (c === "%" || c === "&" || c === "#") push({
			t: "bad",
			s: i,
			e: i + 1,
			why: `“${c}”在 LaTeX 中有特殊含义，应写作 \\${c}`
		});
		else if (c === "\n") {
			let e = i + 1;
			while (e < s.length && /\s/.test(s[e])) e++;
			push({
				t: "break",
				s: i,
				e
			});
		} else i++;
	}
	flush(s.length);
	return out;
}
const normMath = (t) => t.replace(/\\(,|;|:|!| )/g, "").replace(/\s+/g, "").replace(/\\(left|right)(?![a-z])/g, "").replace(/\\[dt]frac/g, "\\frac").replace(/\\leq(?![a-z])/g, "\\le").replace(/\\geq(?![a-z])/g, "\\ge").replace(/\\ne(?![a-z])/g, "\\neq");
/** 受保护元素的指纹：公式、引用、标签、脚注等。用来比较修改前后是否丢失内容。 */
function protectedTokens(s) {
	const out = [];
	for (const k of tokenize(s)) {
		const src = s.slice(k.s, k.e);
		if (k.t === "math") out.push({
			key: "m:" + normMath(k.tex),
			src,
			kind: "公式"
		});
		else if (k.t === "display") out.push({
			key: "d:" + normMath(src),
			src,
			kind: "行间公式"
		});
		else if (k.t === "env") out.push({
			key: "e:" + src,
			src,
			kind: "环境"
		});
		else if (k.t === "open" && k.cmd === "footnote") out.push({
			key: "fn",
			src: "\\footnote{…}",
			kind: "脚注"
		});
		else if (k.t === "atom" && (REF_CMDS.has(k.cmd) || ARG_ATOMS.has(k.cmd) || k.cmd === "DA" || !KNOWN_CMDS.has(k.cmd)) && !["~", "{}"].includes(k.cmd)) out.push({
			key: `c:${src.trim()}`,
			src: src.trim(),
			kind: REF_CMDS.has(k.cmd) ? "交叉引用" : "命令"
		});
	}
	return out;
}
// src/core/extra.ts
const EXTRA = {
	0: {
		file: "chapters/preface.tex",
		name: "前言",
		intro: "题词",
		slug: "preface"
	},
	21: {
		file: "main.tex",
		name: "书名与各部分标题",
		intro: "书名与各部分标题",
		slug: "titles"
	},
	22: {
		file: "terminology.tex",
		name: "译名对照表",
		intro: "说明",
		slug: "terms"
	}
};
const pad2 = (n) => String(n).padStart(2, "0");
const chapterFile = (ch) => EXTRA[ch]?.file ?? `chapters/ch${pad2(ch)}.tex`;
/** “第 6 章”或“前言”。 */
const chNo = (ch) => EXTRA[ch]?.name ?? `第 ${ch} 章`;
/** 译名对照表按首字母分组，每组几十到一百多条，便于在手机上分批审校。 */
const GROUPS = {
	数学术语: [
		"AB",
		"C",
		"D",
		"EFG",
		"HIJK",
		"LM",
		"NOP",
		"QR",
		"S",
		"TUVWXYZ"
	],
	经济术语: [
		"ABC",
		"DEFGH",
		"IJKL",
		"MNO",
		"PQR",
		"STUVWXYZ"
	]
};
function groupOf(section, letter) {
	const g = GROUPS[section];
	if (!g) return section;
	const s = g.find((x) => x.includes(letter || "A")) ?? g[g.length - 1];
	return `${section} ${s.length > 1 ? `${s[0]}–${s[s.length - 1]}` : s}`;
}
// src/core/segment.ts
const CONTAINERS = /* @__PURE__ */ new Set([
	"example",
	"namedthm",
	"defbox",
	"remark",
	"theorem",
	"definition",
	"quote",
	"enumerate",
	"itemize",
	"center",
	"figure",
	"figure*",
	"table",
	"table*",
	"proof",
	"description",
	"flushright",
	"flushleft",
	"minipage"
]);
const MATH_ENVS = /* @__PURE__ */ new Set([
	"align",
	"align*",
	"equation",
	"equation*",
	"gather",
	"gather*",
	"multline",
	"multline*",
	"eqnarray",
	"eqnarray*"
]);
const TABLES = /* @__PURE__ */ new Set([
	"tabular",
	"tabular*",
	"tabularx",
	"longtable"
]);
const HEADINGS = {
	part: "subsection",
	chapter: "chapter",
	section: "section",
	subsection: "subsection",
	subsubsection: "subsection",
	paragraph: "subsection"
};
const BLANK = "% 此处无需译文";
const isBlank = /^%[ \t]*此处无需译文[^\n]*$/, LEAD = /^%[ \t]*此处无需译文[^\n]*\s*/;
/** 译文写进源文件的样子。joined：与上一段之间只隔着空白。 */
const toSource = (text, joined) => !text ? BLANK : joined && /^\\(?:\[|begin\{)/.test(text) ? `${BLANK}\n${text}` : text;
const DECL = /^(?:\\(?:itshape|upshape|bfseries|par|medskip|smallskip|bigskip|raggedleft|raggedright|centering|noindent|small|footnotesize|normalsize)(?![a-zA-Z])|\\vspace\*?\{[^}]*\}|\\addcontentsline(?:\{[^}]*\}){3}|\{\}|%(?![ \t]*此处无需译文)[^\n]*(?:\n|$)|\s)+/;
function segment(src, chapter = -1) {
	return EXTRA[chapter] && /^\s*(?:%[^\n]*\n\s*)*\\documentclass/.test(src) ? whole(src, chapter) : body(src, chapter);
}
/** 自带导言区的文件：main.tex 只取书名、各部分标题和正文说明；terminology.tex 再把长表拆成逐条的译名。其余全部是胶水。 */
function whole(src, chapter) {
	const out = [], hide = (s) => s.replace(/[^\n]/g, " "), at = src.indexOf("\\begin{document}"), sec = `${chapter}.0`;
	const t = /\\title\{/.exec(src.slice(0, Math.max(0, at)));
	if (t) {
		const s = t.index + t[0].length, e = matchBrace(src, s - 1) - 1;
		let k = 0;
		for (const m of src.slice(s, e).matchAll(/((?:\\\\(?:\[[^\]]*\])?|\\[a-zA-Z]+\s*|\s)*)((?:(?!\\\\)[^])+)/g)) {
			const a = s + m.index + m[1].length, x = m[2].trimEnd();
			if (x) out.push({
				kind: k ? "subsection" : "chapter",
				start: a,
				end: a + x.length,
				text: x,
				section: sec,
				path: [{
					i: 0,
					t: k++ ? "subsection" : "chapter"
				}]
			});
		}
	}
	let doc = hide(src.slice(0, at + 16)) + src.slice(at + 16).replace(/\\end\{document\}[^]*$|\\(?:frontmatter|mainmatter|backmatter|maketitle|tableofcontents|clearpage|newpage)(?![a-zA-Z])|\\IfFileExists\{[^}]*\}\{(?:[^{}]|\{[^}]*\})*\}\{[^}]*\}|\\(?:input|include)\{[^}]*\}/g, hide);
	if (chapter !== 22) return [...out, ...body(doc, chapter)];
	const terms = [], order = [], group = (n) => {
		let i = order.indexOf(n);
		if (i < 0) i = order.push(n) - 1;
		return i + 1;
	};
	doc = doc.replace(/\\begin\{longtable\}[^]*?\\end\{longtable\}/g, (tab, p) => {
		const name = [...doc.slice(0, p).matchAll(/\\section\{([^}]*)\}/g)].pop()?.[1] ?? "";
		let letter = "", q = tab.lastIndexOf("\\endfoot");
		q = q < 0 ? 0 : q + 8;
		for (const row of tab.slice(q).matchAll(/((?:\\\\|[^\\]|\\[^\\])*?)\\\\\*?(?:\[[^\]]*\])?(?=\s*(?:\n|$))/g)) {
			const r = row[1], head = /\\multicolumn.*\\textbf\{([^}]*)\}/.exec(r);
			if (head) {
				letter = head[1];
				continue;
			}
			const cut = [...r.matchAll(/\\&|&/g)].filter((m) => m[0] === "&").map((m) => m.index);
			if (cut.length < 1) continue;
			const en = r.slice(0, cut[0]).trim(), raw = r.slice(cut[0] + 1, cut[1] ?? r.length), zh = raw.trim();
			if (!zh) continue;
			const a = p + q + row.index + cut[0] + 1 + (raw.length - raw.trimStart().length), g = groupOf(name, letter), i = group(g);
			terms.push({
				kind: "term",
				start: a,
				end: a + zh.length,
				text: zh,
				section: `${chapter}.${i}`,
				path: [{
					i,
					t: "group",
					name: g
				}, {
					i: 0,
					t: "term",
					name: en,
					n: cut[1] === void 0 ? "" : r.slice(cut[1] + 1).trim()
				}]
			});
		}
		return hide(tab);
	});
	const rest = body(doc, chapter).map((b) => b.path[0]?.t !== "section" ? b : {
		...b,
		kind: "subsection",
		section: terms.find((t) => t.start > b.start)?.section ?? sec,
		path: [{
			i: 0,
			t: "group",
			name: terms.find((t) => t.start > b.start)?.path[0].name
		}, {
			i: b.path[0].i,
			t: "subsection"
		}]
	});
	return [...out, ...[...rest, ...terms].sort((a, b) => a.start - b.start)];
}
function body(src, chapter) {
	const out = [];
	const stack = [];
	let ctxNo = 0, sec = 0, sub = 0, parts = 0, section = `${chapter}.0`;
	let start = -1, end = -1, sawDisplay = false;
	let i = 0;
	const n = src.length;
	const emit = (kind, s, e) => {
		while (s < e && /\s/.test(src[s])) s++;
		while (e > s && /\s/.test(src[e - 1])) e--;
		if (e > s) out.push({
			kind,
			start: s,
			end: e,
			text: src.slice(s, e).replace(LEAD, ""),
			section,
			path: stack.map((c) => ({ ...c }))
		});
	};
	const flush = () => {
		if (start >= 0) emit("para", start, end);
		start = end = -1;
		sawDisplay = false;
	};
	const begin = (at) => {
		if (start < 0) start = at;
	};
	const popItem = () => {
		if (stack.length && stack[stack.length - 1].t === "item") stack.pop();
	};
	while (i < n) {
		const c = src[i];
		if (c === "%") {
			const nl = src.indexOf("\n", i), e = nl < 0 ? n : nl;
			if (isBlank.test(src.slice(i, e))) {
				flush();
				start = i;
				end = i = e;
				sawDisplay = true;
				continue;
			}
			if (start < 0 || isBlank.test(src.slice(start, end))) {
				i = e;
				continue;
			}
			end = e;
			i = e;
			continue;
		}
		if (/\s/.test(c)) {
			const m = /^\s+/.exec(src.slice(i, i + 4e3))[0];
			const blank = (m.match(/\n/g) || []).length > 1;
			const next = i + m.length;
			if (blank && start >= 0 && !src.startsWith("\\[", next)) flush();
			i = next;
			continue;
		}
		if (c === "\\") {
			const w = /^\\([a-zA-Z]+)(\*?)/.exec(src.slice(i, i + 40));
			const cmd = w ? w[1] : "";
			if (src.startsWith("\\[", i)) {
				const e = mathEnd(src, i);
				const stop = e < 0 ? n : e;
				begin(i);
				end = stop;
				sawDisplay = true;
				i = stop;
				const p = /^[，。；：、,.;:)）]+/.exec(src.slice(i, i + 5));
				if (p) {
					i += p[0].length;
					end = i;
				}
				continue;
			}
			if (HEADINGS[cmd]) {
				flush();
				while (stack.length) stack.pop();
				let b = i + w[0].length;
				if (src[b] === "[") b = matchBrace(src, b);
				const e = matchBrace(src, b);
				if (cmd === "section" && (!w[2] || chapter === 0)) {
					sec++;
					sub = 0;
					section = `${chapter}.${sec}`;
				}
				if (cmd === "subsection" && !w[2]) sub++;
				const no = w[2] || chapter === 22 ? void 0 : cmd === "part" ? `第${"一二三四五六七八九"[parts++]}部分` : cmd === "chapter" ? String(chapter) : cmd === "section" ? section : cmd === "subsection" ? `${section}.${sub}` : void 0;
				stack.push({
					i: ++ctxNo,
					t: cmd,
					n: no
				});
				emit(HEADINGS[cmd], b + 1, e - 1);
				stack.pop();
				i = e;
				const l = /^\s*\\label\{[^}]*\}/.exec(src.slice(i, i + 80));
				if (l) i += l[0].length;
				continue;
			}
			if (cmd === "begin") {
				const m = /^\\begin\{([a-zA-Z*]+)\}/.exec(src.slice(i, i + 60));
				const env = m ? m[1] : "";
				if (MATH_ENVS.has(env)) {
					const e = envEnd(src, i, env);
					begin(i);
					i = end = e < 0 ? n : e;
					sawDisplay = true;
					continue;
				}
				flush();
				if (TABLES.has(env) || !CONTAINERS.has(env)) {
					const e = envEnd(src, i, env), stop = e < 0 ? n : e;
					emit(TABLES.has(env) ? "table" : "raw", i, stop);
					i = stop;
					continue;
				}
				let p = i + m[0].length;
				const ctx = {
					i: ++ctxNo,
					t: env.replace("*", "")
				};
				const opt = src[p] === "[" ? matchBrace(src, p) : -1;
				if (opt > 0) p = opt;
				stack.push(ctx);
				const arg = () => {
					if (src[p] !== "{") return null;
					const e = matchBrace(src, p);
					const r = [p + 1, e - 1];
					p = e;
					return r;
				};
				if (env === "example") {
					const a = arg();
					if (a) ctx.n = src.slice(...a);
				} else if (env === "namedthm") {
					const a = arg(), b = arg();
					if (a) ctx.name = src.slice(...a);
					if (b) {
						const raw = src.slice(...b), num = /^[\d.]*\s*/.exec(raw)[0];
						ctx.n = num.trim();
						const rest = raw.slice(num.length), paren = /^（([^]*)）$/.exec(rest);
						if (rest) emit("boxtitle", b[0] + num.length + (paren ? 1 : 0), b[1] - (paren ? 1 : 0));
					}
				} else if (env === "defbox") {
					const a = arg();
					if (a) emit("boxtitle", a[0], a[1]);
				}
				const l = /^\s*\\label\{([^}]*)\}/.exec(src.slice(p, p + 80));
				if (l) {
					ctx.label = l[1];
					p += l[0].length;
				}
				i = p;
				if (ctx.t === "figure") {
					const e = envEnd(src, src.lastIndexOf("\\begin", i), env), stop = e < 0 ? n : e, body = src.slice(i, stop);
					const f = /图\s*(\d+\.\d+\.\d+[a-z]?)/.exec(body);
					if (f) ctx.fig = f[1];
					const cap = /\\caption\*?\{/.exec(body);
					if (cap) {
						const b = i + cap.index + cap[0].length - 1;
						emit("caption", b + 1, matchBrace(src, b) - 1);
					}
					stack.pop();
					i = stop;
				}
				continue;
			}
			if (cmd === "end") {
				flush();
				popItem();
				stack.pop();
				const m = /^\\end\{[a-zA-Z*]+\}/.exec(src.slice(i, i + 60));
				i += m ? m[0].length : 4;
				continue;
			}
			if (cmd === "item") {
				flush();
				popItem();
				const list = stack[stack.length - 1];
				const k = list && (list.count = (list.count || 0) + 1) || 1;
				const ctx = {
					i: ++ctxNo,
					t: "item",
					n: String(k)
				};
				stack.push(ctx);
				let p = i + 5;
				if (src[p] === "[") p = matchBrace(src, p);
				const g = /^\s*(?:\{\}\s*)?(\\DA(?:\{\})?\s*)?(?:\{\}\s*)?/.exec(src.slice(p, p + 40));
				if (g[1]) ctx.da = true;
				i = p + g[0].length;
				continue;
			}
			if (cmd === "par") flush();
			if (start < 0) {
				const d = DECL.exec(src.slice(i, i + 400));
				if (d) {
					i += d[0].length;
					continue;
				}
			}
			if (sawDisplay) flush();
			begin(i);
			if (src[i + 1] === "(") {
				const e = mathEnd(src, i);
				i = e < 0 ? n : e;
			} else i += w ? w[0].length : 2;
			end = i;
			continue;
		}
		if (sawDisplay) flush();
		if (start < 0 && src.startsWith("{}", i)) {
			i += 2;
			continue;
		}
		begin(i);
		if (c === "$") {
			const e = mathEnd(src, i);
			i = e < 0 ? n : e;
		} else if (c === "{") {
			const e = matchBrace(src, i);
			i = e < 0 ? n : e;
		} else i++;
		end = i;
	}
	flush();
	for (const b of out) for (const p of b.path) delete p.count;
	return out;
}
/** 把若干段落的新文字写回源文件；其余字节保持不变。 */
function splice(src, edits) {
	let r = "", at = 0;
	for (const e of [...edits].sort((a, b) => a.start - b.start)) {
		if (e.start < at) throw new Error("重叠的替换区间");
		r += src.slice(at, e.start) + e.text;
		at = e.end;
	}
	return r + src.slice(at);
}
// src/core/sentences.ts
const ABBR = /(?:^|[\s(“"])(?:e\.g|i\.e|cf|vs|etc|Figs?|Eqs?|Ex|Sec|Secs|Ch|No|Nos|Dr|Prof|Mr|Mrs|Ms|St|w\.r\.t|resp|approx|pp?|vol|ed|eds|al|[A-Z])\.$/;
/** 把一段文字切成首尾相接的句子区间；行间公式单独成句；公式和脚注内部不切。 */
function sentences(s) {
	const toks = tokenize(s), cuts = /* @__PURE__ */ new Set();
	let depth = 0;
	toks.forEach((t, k) => {
		if (t.t === "open") depth++;
		else if (t.t === "close") {
			depth--;
			if (!depth && t.cmd === "footnote" && /[。！？.?!][”’）)」]*$/.test(s.slice(0, toks[t.pair].s))) cuts.add(t.e);
		} else if (t.t === "display" && !depth) {
			cuts.add(t.s);
			cuts.add(t.e);
		} else if (t.t === "text" && !depth) {
			const src = s.slice(t.s, t.e);
			for (const m of src.matchAll(/[。！？][”’）)」』]*/g)) {
				const at = t.s + m.index + m[0].length;
				if (at === t.e && toks[k + 1]?.t === "open" && toks[k + 1].cmd === "footnote") continue;
				cuts.add(at);
			}
			for (const m of src.matchAll(/[.?!][”’"')\]]*(\s+|$)/g)) {
				const at = t.s + m.index + m[0].length;
				if (!m[1] && !(at === t.e && toks[k + 1]?.t === "break")) continue;
				if (ABBR.test(src.slice(Math.max(0, m.index - 8), m.index + 1))) continue;
				const nx = s.slice(at, at + 2);
				if (at < s.length && !/^[A-Z“"‘(\[$\\]/.test(nx)) continue;
				cuts.add(at);
			}
			for (const m of src.matchAll(/　+(?=[(（][a-z0-9ivx]+[)）]|[ivx]+\.)/g)) cuts.add(t.s + m.index + m[0].length);
		} else if (t.t === "atom" && !depth && t.cmd === "qquad" && /^\s*\([a-z0-9]+\)/.test(s.slice(t.e, t.e + 8))) cuts.add(t.e);
	});
	const out = [];
	let at = 0;
	for (const c of [...cuts].sort((x, y) => x - y)) if (c > at && c <= s.length) {
		if (!s.slice(at, c).trim() && out.length) out[out.length - 1].e = c;
		else out.push({
			s: at,
			e: c
		});
		at = c;
	}
	if (at < s.length) {
		if (!s.slice(at).trim() && out.length) out[out.length - 1].e = s.length;
		else out.push({
			s: at,
			e: s.length
		});
	}
	return out;
}
// src/core/diff.ts
/** 最长公共子序列的匹配对（Myers O(ND)）。 */
function lcs(a, b) {
	let lo = 0;
	const pre = [], post = [];
	while (lo < a.length && lo < b.length && a[lo] === b[lo]) {
		pre.push([lo, lo]);
		lo++;
	}
	let ea = a.length, eb = b.length;
	while (ea > lo && eb > lo && a[ea - 1] === b[eb - 1]) {
		ea--;
		eb--;
		post.unshift([ea, eb]);
	}
	const A = a.slice(lo, ea), B = b.slice(lo, eb), n = A.length, m = B.length, max = n + m, off = max + 1;
	if (!n || !m) return [...pre, ...post];
	let v = new Int32Array(2 * max + 3);
	const trace = [];
	outer: for (let d = 0; d <= max; d++) {
		trace.push(v.slice());
		for (let k = -d; k <= d; k += 2) {
			let x = k === -d || k !== d && v[off + k - 1] < v[off + k + 1] ? v[off + k + 1] : v[off + k - 1] + 1;
			let y = x - k;
			while (x < n && y < m && A[x] === B[y]) {
				x++;
				y++;
			}
			v[off + k] = x;
			if (x >= n && y >= m) break outer;
		}
	}
	const mid = [];
	let x = n, y = m;
	for (let d = trace.length - 1; d >= 0 && (x > 0 || y > 0); d--) {
		const w = trace[d], k = x - y;
		const pk = k === -d || k !== d && w[off + k - 1] < w[off + k + 1] ? k + 1 : k - 1;
		const px = d ? w[off + pk] : 0, py = d ? px - pk : 0;
		while (x > px && y > py && x > 0 && y > 0) {
			x--;
			y--;
			mid.push([lo + x, lo + y]);
		}
		if (d) {
			x = px;
			y = py;
		}
	}
	return [
		...pre,
		...mid.reverse(),
		...post
	];
}
function merge3(base, ours, theirs) {
	if (ours === theirs || theirs === base) return {
		clean: true,
		text: ours
	};
	if (ours === base) return {
		clean: true,
		text: theirs
	};
	const cut = (s) => sentences(s).map((r) => s.slice(r.s, r.e));
	const O = cut(base), A = cut(ours), B = cut(theirs);
	const ma = new Map(lcs(O, A)), mb = new Map(lcs(O, B));
	let o = 0, a = 0, b = 0, text = "", clean = true;
	while (o < O.length || a < A.length || b < B.length) {
		if (o < O.length && ma.get(o) === a && mb.get(o) === b) {
			text += O[o];
			o++;
			a++;
			b++;
			continue;
		}
		let e = o;
		while (e < O.length && !(ma.has(e) && mb.has(e))) e++;
		const ea = e < O.length ? ma.get(e) : A.length, eb = e < O.length ? mb.get(e) : B.length;
		const so = O.slice(o, e).join(""), sa = A.slice(a, ea).join(""), sb = B.slice(b, eb).join("");
		if (sa === sb || sb === so) text += sa;
		else if (sa === so) text += sb;
		else {
			clean = false;
			text += sa;
		}
		o = e;
		a = ea;
		b = eb;
	}
	return {
		clean: clean && !!(text || !ours || !theirs),
		text
	};
}
// src/core/align.ts
function grams(s) {
	const m = /* @__PURE__ */ new Map();
	for (let i = 0; i < s.length - 1; i++) {
		const g = s.slice(i, i + 2);
		m.set(g, (m.get(g) || 0) + 1);
	}
	return m;
}
function similarity(a, b) {
	if (a === b) return 1;
	if (a.length < 2 || b.length < 2) return 0;
	const x = grams(a), y = grams(b);
	let hit = 0;
	for (const [k, v] of x) hit += Math.min(v, y.get(k) || 0);
	return 2 * hit / (a.length + b.length - 2);
}
/** 返回 cur 中每个段落对应的 base 下标（-1 表示新增）。 */
function alignBlocks(base, cur) {
	const key = (u, i, l) => u.text ? u.kind + "\0" + u.text : (l === base ? "" : "") + i, map = new Array(cur.length).fill(-1);
	const anchors = lcs(base.map(key), cur.map(key));
	let i = 0, j = 0;
	for (const [x, y] of [...anchors, [base.length, cur.length]]) {
		if (x > i && y > j) gap(base, cur, i, x, j, y, map);
		if (y < cur.length) map[y] = x;
		i = x + 1;
		j = y + 1;
	}
	return map;
}
function gap(base, cur, i0, i1, j0, j1, map) {
	const n = i1 - i0, m = j1 - j0;
	const same = n === m && base.slice(i0, i1).every((u, k) => u.kind === cur[j0 + k].kind);
	const S = (i, j) => {
		const a = base[i0 + i], b = cur[j0 + j];
		if (a.kind !== b.kind) return -1;
		const s = similarity(a.text, b.text);
		return s >= .3 || same && i === j ? s + .05 : -1;
	};
	const D = Array.from({ length: n + 1 }, () => new Float64Array(m + 1));
	for (let i = 1; i <= n; i++) for (let j = 1; j <= m; j++) D[i][j] = Math.max(D[i - 1][j], D[i][j - 1], D[i - 1][j - 1] + Math.max(0, S(i - 1, j - 1)));
	for (let i = n, j = m; i && j;) {
		const s = S(i - 1, j - 1);
		if (s > 0 && D[i][j] === D[i - 1][j - 1] + s) {
			map[j0 + j - 1] = i0 + i - 1;
			i--;
			j--;
		} else if (D[i][j] === D[i - 1][j]) i--;
		else j--;
	}
}
// src/core/table.ts
function parseTable(src) {
	const m = /^\\begin\{(tabular\*?|tabularx|longtable)\}(?:\[[^\]]*\])?/.exec(src);
	if (!m) return null;
	let p = m[0].length;
	if (m[1] !== "tabular" && m[1] !== "longtable") p = matchBrace(src, p);
	const c1 = matchBrace(src, p);
	const cols = src.slice(p + 1, c1 - 1).replace(/[@!><]\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}/g, "").replace(/[^lcrpmbX]/g, "");
	const end = src.lastIndexOf("\\end{");
	const rows = [];
	const rules = [];
	let row = [], s = c1, i = c1;
	const cell = (e) => {
		let a = s;
		while (a < e && /\s/.test(src[a])) a++;
		let b = e;
		while (b > a && /\s/.test(src[b - 1])) b--;
		let span = 1, align = cols[row.reduce((n, c) => n + c.span, 0)] || "l";
		const mc = /^\\multicolumn\{(\d+)\}\{([^}]*)\}\{/.exec(src.slice(a, b));
		if (mc) {
			span = +mc[1];
			align = mc[2].replace(/[^lcr]/g, "") || "c";
			const o = a + mc[0].length - 1;
			a = o + 1;
			b = matchBrace(src, o) - 1;
		}
		row.push({
			s: a,
			e: b,
			span,
			align
		});
	};
	while (i < end) {
		if (src[i] === "$") {
			i = mathEnd(src, i);
			if (i < 0) return null;
			continue;
		}
		if (src[i] === "{") {
			i = matchBrace(src, i);
			if (i < 0) return null;
			continue;
		}
		if (src[i] === "&") {
			cell(i);
			s = ++i;
			continue;
		}
		if (src[i] === "\\") {
			if (src[i + 1] === "\\") {
				cell(i);
				rows.push(row);
				row = [];
				i += 2;
				const o = /^\s*\[[^\]]*\]/.exec(src.slice(i, i + 20));
				if (o) i += o[0].length;
				s = i;
				continue;
			}
			const r = /^\\(toprule|midrule|bottomrule|hline|cmidrule(?:\([^)]*\))?\{[^}]*\}|cline\{[^}]*\})/.exec(src.slice(i, i + 40));
			if (r) {
				rules.push(rows.length);
				i += r[0].length;
				s = i;
				continue;
			}
			if (src[i + 1] === "(") {
				i = mathEnd(src, i);
				if (i < 0) return null;
				continue;
			}
			i += 2;
			continue;
		}
		i++;
	}
	if (src.slice(s, end).trim()) cell(end);
	if (row.length) rows.push(row);
	return {
		rows,
		rules,
		cols
	};
}
/** 去掉单元格文字后的骨架，用来确认表格结构没有变化。 */
function tableSkeleton(src) {
	const t = parseTable(src);
	if (!t) return src;
	let r = "", at = 0;
	for (const c of t.rows.flat()) {
		r += src.slice(at, c.s) + "¤";
		at = c.e;
	}
	return r + src.slice(at);
}
// src/core/validate.ts
function validateEdit(oldText, newText, kind) {
	const r = {
		errors: [],
		missing: [],
		added: []
	};
	const none = !newText.trim();
	if (none && kind !== "para") {
		r.errors.push("译文不能为空");
		return r;
	}
	if (none && oldText.trim()) r.blank = true;
	if (/[\u0000-\u0008\u000b\u000c\u000e-\u001f\u200b\ufeff]/.test(newText)) r.errors.push("含有不可见的控制字符");
	if (kind === "table") {
		if (!parseTable(newText) || tableSkeleton(oldText) !== tableSkeleton(newText)) r.errors.push("表格的行列结构发生了变化");
		else for (const c of parseTable(newText).rows.flat()) inline(newText.slice(c.s, c.e), oldText, r);
	} else if (kind === "raw") {
		const c = (s) => (s.match(/\\(begin|end)\{[^}]*\}/g) || []).join();
		if (c(oldText) !== c(newText)) r.errors.push("环境结构发生了变化");
	} else {
		inline(newText, oldText, r);
		if (!r.errors.length) {
			if (kind === "para") {
				const g = segment(newText);
				if (!none && (g.length !== 1 || g[0].start !== 0 || g[0].end !== newText.length || g[0].kind !== "para")) r.errors.push("一个段落里不能再分段，也不能加入标题、列表等结构");
			} else if (/\n\s*\n/.test(newText)) r.errors.push("标题中不能换段");
			if (kind === "term" && /\n|\\\\|&/.test(newText.replace(/\\&/g, ""))) r.errors.push("译名只能写在一行里，不能包含换行或 &");
		}
	}
	const inside = (t) => kind === "table" && parseTable(t) ? parseTable(t).rows.flat().flatMap((c) => protectedTokens(t.slice(c.s, c.e))) : protectedTokens(t);
	const a = inside(oldText), b = inside(newText);
	const minus = (x, y) => {
		const k = y.map((t) => t.key);
		return x.filter((t) => {
			const i = k.indexOf(t.key);
			if (i < 0) return true;
			k.splice(i, 1);
			return false;
		}).map(({ src, kind }) => ({
			src,
			kind
		}));
	};
	r.missing = minus(a, b);
	r.added = minus(b, a);
	const labels = (s) => s.match(/\\label\{[^}]*\}/g) || [];
	if (labels(oldText).some((l) => !newText.includes(l))) r.errors.push("不能删除编号标签（其他章节可能引用它）");
	return r;
}
function inline(s, old, r) {
	for (const t of tokenize(s)) if (t.t === "bad") r.errors.push(t.why);
	else if (t.t === "env" && !old.includes(s.slice(t.s, t.e))) r.errors.push("不能在段落中加入新的环境");
	else if (t.t === "atom" && !KNOWN_CMDS.has(t.cmd) && t.cmd !== "~" && t.cmd !== "{}" && !old.includes(s.slice(t.s, t.e).trim())) r.errors.push(`不认识的命令 ${s.slice(t.s, t.e)}`);
}
/** 保存前的轻微整理：去掉首尾空白与空的强调标记。 */
const tidy = (s) => s.replace(/\\(emph|textbf|textit)\{\}/g, "").replace(/^\s+|\s+$/g, "");
// sync/plan.ts
function plan(chapter, known, file, newId) {
	const segs = segment(file, chapter);
	const map = alignBlocks(known.map((k) => ({
		kind: k.kind,
		text: k.synced_zh
	})), segs.map((s) => ({
		kind: s.kind,
		text: s.text
	})));
	const p = {
		segs,
		ids: [],
		inbound: [],
		conflicts: [],
		outbound: [],
		confirm: [],
		layout: null
	};
	let fresh = 0;
	const inserted = [], blocks = [];
	let moved = false;
	const used = /* @__PURE__ */ new Set();
	segs.forEach((s, i) => {
		const k = map[i] >= 0 ? known[map[i]] : null, ord = (i + 1) * 10, path = JSON.stringify(s.path);
		if (!k) {
			const id = newId(fresh++);
			p.ids.push(id);
			inserted.push({
				id,
				ord,
				section: s.section,
				kind: s.kind,
				path,
				zh: s.text
			});
			return;
		}
		used.add(map[i]);
		p.ids.push(k.id);
		blocks.push({
			id: k.id,
			ord,
			section: s.section,
			path
		});
		if (k.path !== path || k.section !== s.section) moved = true;
		const ours = k.zh, theirs = s.text;
		let base = k.synced_zh;
		if (ours === theirs) {
			if (base !== theirs || k.conflict) p.confirm.push({
				id: k.id,
				text: theirs
			});
			return;
		}
		if (theirs !== base && ours !== base && k.past?.().includes(theirs)) base = theirs;
		if (theirs === base) {
			if (!k.conflict) p.outbound.push({
				id: k.id,
				text: ours,
				by: k.by
			});
			return;
		}
		if (ours === base) {
			p.inbound.push({
				id: k.id,
				rev: k.rev,
				text: theirs,
				theirs
			});
			return;
		}
		const m = merge3(base, ours, theirs);
		if (m.clean && !validateEdit(theirs, m.text, s.kind).errors.length) p.inbound.push({
			id: k.id,
			rev: k.rev,
			text: m.text,
			theirs
		});
		else p.conflicts.push({
			id: k.id,
			base,
			theirs
		});
	});
	const deleted = known.filter((_, i) => !used.has(i)).map((k) => k.id);
	if (moved || inserted.length || deleted.length || blocks.some((b, i) => i && known.find((k) => k.id === b.id).ord <= known.find((k) => k.id === blocks[i - 1].id).ord)) p.layout = {
		blocks,
		inserted,
		deleted
	};
	return p;
}
/** 写回并复核：除目标段落外，其余字节、段落数量和结构都不能变化。不合格的段落会被剔除并报告，不连累同章的其他修改。 */
function apply(chapter, file, pl, out) {
	const rejected = [], ok = [];
	for (const o of out) {
		const i = pl.ids.indexOf(o.id), s = pl.segs[i];
		if (!s) {
			rejected.push({
				id: o.id,
				why: "在 Overleaf 上找不到对应段落"
			});
			continue;
		}
		const c = validateEdit(s.text, o.text, s.kind);
		if (c.errors.length) rejected.push({
			id: o.id,
			why: c.errors.join("；")
		});
		else ok.push({
			i,
			...o
		});
	}
	const joined = (i) => i > 0 && pl.segs[i - 1].kind === "para" && !file.slice(pl.segs[i - 1].end, pl.segs[i].start).trim();
	const write = (xs) => splice(file, xs.map((o) => ({
		start: pl.segs[o.i].start,
		end: pl.segs[o.i].end,
		text: toSource(o.text, joined(o.i))
	})));
	const glue = (src, g) => {
		let r = "", at = 0;
		for (const s of g) {
			r += src.slice(at, s.start) + "";
			at = s.end;
		}
		return r + src.slice(at);
	};
	const intact = (xs) => {
		const text = write(xs), again = segment(text, chapter), want = new Map(xs.map((o) => [o.i, o.text]));
		return again.length === pl.segs.length && glue(text, again) === glue(file, pl.segs) && again.every((s, i) => s.text === (want.get(i) ?? pl.segs[i].text));
	};
	let use = ok;
	if (!intact(ok)) {
		use = [];
		for (const o of ok) if (intact([...use, o])) use.push(o);
		else rejected.push({
			id: o.id,
			why: "写回后会打乱前后段落的划分"
		});
	}
	return {
		text: write(use),
		done: use.map(({ id, text }) => ({
			id,
			text
		})),
		rejected
	};
}
// src/core/review.ts
/** 某人的审校对当前文本是否仍然有效。 */
const markState = (m, hash) => m.status === "reviewed" && m.hash !== hash ? "stale" : m.status;
function blockState(marks, hash) {
	const s = marks.map((m) => markState(m, hash));
	return s.includes("reviewed") ? "reviewed" : s.includes("stale") ? "stale" : s.includes("reviewing") ? "reviewing" : "none";
}
/** 文本指纹（FNV-1a 64 位），只用于判断文本是否变化。 */
function hash$1(s) {
	let h = 14695981039346656037n;
	for (let i = 0; i < s.length; i++) {
		h ^= BigInt(s.charCodeAt(i));
		h = BigInt.asUintN(64, h * 1099511628211n);
	}
	return h.toString(16).padStart(16, "0");
}
// src/core/ledger.ts
const NEVER = {
	finished: 0,
	status: "never",
	fails: 0,
	message: "",
	url: "",
	files: {},
	runs: []
};
const dir = (ch) => "ch" + pad2(ch);
const P = {
	book: "book.json",
	status: "sync/status.json",
	request: "sync/request.json",
	summary: (ch) => `summary/${dir(ch)}.json`,
	dir,
	layout: (ch) => `${dir(ch)}/layout.json`,
	rows: (ch, sec) => `${dir(ch)}/${sec}.json`,
	hist: (id) => `${id.slice(0, 4)}/history/${id}.json`
};
const chapterOf = (id) => Number(id.slice(2, 4));
const memo = /* @__PURE__ */ new Map();
function hash(s) {
	let h = memo.get(s);
	if (h === void 0) {
		if (memo.size > 2e4) memo.clear();
		memo.set(s, h = hash$1(s));
	}
	return h;
}
/** 每个条目占一行：便于 Git 压缩，也便于直接阅读差异。 */
const dump = (o) => Array.isArray(o) ? `[\n${o.map((x) => JSON.stringify(x)).join(",\n")}\n]\n` : `{\n${Object.entries(o).filter(([, v]) => v !== void 0).map(([k, v]) => `${JSON.stringify(k)}: ${Array.isArray(v) && v.length && typeof v[0] === "object" && !Array.isArray(v[0]) ? `[\n${v.map((x) => JSON.stringify(x)).join(",\n")}\n]` : JSON.stringify(v)}`).join(",\n")}\n}\n`;
const MAX_TEXT = 4e4;
const okId = (s) => typeof s === "string" && /^[\w-]{8,64}$/.test(s);
const clampAt = (at, now) => Number.isFinite(at) && at > now - 7776e6 ? Math.min(at, now) : now;
const marksOf = (r) => (r.marks ?? []).map(([reviewer, status, hash, at]) => ({
	reviewer,
	status,
	hash,
	at
}));
const stateOf = (r) => r.marks?.length ? blockState(marksOf(r), hash(r.zh)) : "none";
/** 一份账本快照：读取走 read，改动记在 out 里，由调用者一次性提交。 */
var Ledger = class {
	read;
	out = /* @__PURE__ */ new Map();
	seen = /* @__PURE__ */ new Map();
	constructor(read) {
		this.read = read;
	}
	get(path, none) {
		if (!this.seen.has(path)) {
			const t = this.read(path);
			this.seen.set(path, t === void 0 ? none() : JSON.parse(t));
		}
		return this.seen.get(path);
	}
	put(path, v) {
		this.seen.set(path, v);
		this.out.set(path, v);
	}
	files() {
		return Object.fromEntries([...this.out].map(([p, v]) => [p, dump(v)]));
	}
	chapters() {
		return this.get(P.book, () => ({ chapters: [] })).chapters;
	}
	status() {
		return this.get(P.status, () => NEVER);
	}
	requested() {
		return this.get(P.request, () => ({ at: 0 })).at;
	}
	layout(ch) {
		return this.get(P.layout(ch), () => []);
	}
	rows(ch, sec) {
		return this.get(P.rows(ch, sec), () => ({}));
	}
	hist(id) {
		return this.get(P.hist(id), () => ({
			versions: [],
			reviews: [],
			ops: []
		}));
	}
	sections(ch) {
		return [...new Set(this.layout(ch).map((i) => i.section))];
	}
	index = /* @__PURE__ */ new Map();
	at(id) {
		if (!this.index.size || !this.index.has(id)) {
			const ch = chapterOf(id);
			this.layout(ch).forEach((item, ord) => this.index.set(item.id, {
				item,
				ord
			}));
		}
		return this.index.get(id);
	}
	row(id) {
		const x = this.at(id);
		return x && this.rows(chapterOf(id), x.item.section)[id];
	}
	touch(id, r) {
		const ch = chapterOf(id), sec = this.at(id).item.section, all = this.rows(ch, sec);
		all[id] = r;
		this.put(P.rows(ch, sec), all);
	}
	log(id, r, h) {
		h.ops = h.ops.slice(-60);
		this.put(P.hist(id), h);
		this.touch(id, {
			...r,
			h: (r.h ?? 0) + 1
		});
	}
	block(id) {
		const x = this.at(id), r = this.row(id);
		if (!x || !r) return;
		const term = x.item.kind === "term" ? x.item.path.find((p) => p.t === "term")?.name : "";
		return {
			...x.item,
			en: x.item.en || term || "",
			chapter: chapterOf(id),
			ord: x.ord,
			zh: r.zh,
			rev: r.rev,
			state: stateOf(r),
			conflict: r.conflict,
			by: r.by ?? null,
			at: r.at ?? null,
			synced: r.base === void 0,
			marks: marksOf(r),
			h: r.h ?? 0
		};
	}
	blocks(ch) {
		return this.layout(ch).map((i) => this.block(i.id)).filter((b) => !!b);
	}
	apply(op, user, users, now) {
		const bad = (errors) => ({
			id: String(op?.id),
			status: "invalid",
			errors
		});
		if (!op || !okId(op.id) || typeof op.block !== "string" || typeof op.text !== "string" || op.text.length > MAX_TEXT) return bad(["操作格式不正确"]);
		const r = this.row(op.block), x = this.at(op.block);
		if (!r || !x) return {
			id: op.id,
			status: "gone"
		};
		const h = this.hist(op.block);
		if (h.ops.includes(op.id)) return {
			id: op.id,
			status: "ok"
		};
		const author = users.includes(op.author) ? op.author : user, at = clampAt(op.at, now);
		if (op.type === "review") {
			if (![
				"none",
				"reviewing",
				"reviewed"
			].includes(op.status)) return bad(["未知操作"]);
			const k = hash(op.text), old = r.marks?.find((m) => m[0] === author);
			h.reviews.push({
				reviewer: author,
				status: op.status,
				rev: op.rev | 0,
				hash: k,
				at,
				...op.status === "reviewed" && k !== hash(r.zh) ? { text: op.text } : {}
			});
			h.ops.push(op.id);
			this.log(op.block, !old || at >= old[3] ? {
				...r,
				marks: [...(r.marks ?? []).filter((m) => m[0] !== author), [
					author,
					op.status,
					k,
					at
				]]
			} : r, h);
			return {
				id: op.id,
				status: "ok"
			};
		}
		if (op.type !== "edit") return bad(["未知操作"]);
		let text = tidy(op.text), merged = false;
		const kind = x.item.kind, check = validateEdit(r.rev === op.base_rev ? r.zh : op.base_text, text, kind);
		if (check.errors.length || (check.missing.length || check.blank) && !op.ack) return bad(check.errors.length ? check.errors : [check.blank ? "译文被清空，需要确认" : "有公式或引用被删除，需要确认"]);
		if (r.rev !== op.base_rev && r.zh !== op.base_text) {
			const m = merge3(op.base_text, text, r.zh);
			if (!m.clean || validateEdit(r.zh, m.text, kind).errors.length) return {
				id: op.id,
				status: "conflict"
			};
			merged = m.text !== text;
			text = m.text;
		}
		const c = h.conflict, resolving = op.source === "resolve" && !!c && c.id === op.conflict;
		h.ops.push(op.id);
		if (text === r.zh && !resolving) {
			this.log(op.block, r, h);
			return {
				id: op.id,
				status: "ok"
			};
		}
		const n = {
			...r,
			zh: text,
			rev: r.rev + 1,
			by: author,
			at: now
		}, base = resolving ? c.theirs : r.base ?? r.zh;
		if (base === text) delete n.base;
		else n.base = base;
		if (resolving) {
			delete n.conflict;
			delete h.conflict;
		}
		if (text !== r.zh) {
			const L = h.versions[h.versions.length - 1], src = op.source ?? "web";
			if (L && L.session === op.session && L.author === author && L.rev === r.rev && src === "web" && !h.reviews.some((v) => v.rev === L.rev)) Object.assign(L, {
				after: text,
				rev: n.rev,
				updated_at: now
			});
			else h.versions.push({
				rev: n.rev,
				author,
				source: src,
				before: r.zh,
				after: text,
				session: op.session,
				at,
				updated_at: now
			});
		}
		this.log(op.block, n, h);
		return {
			id: op.id,
			status: "ok",
			merged
		};
	}
	/** Overleaf → 平台。 */
	inbound(id, text, theirs, author, now) {
		const r = this.row(id), h = this.hist(id), n = {
			...r,
			zh: text,
			rev: r.rev + 1,
			by: author,
			at: now
		};
		delete n.conflict;
		delete h.conflict;
		if (theirs === text) delete n.base;
		else n.base = theirs;
		if (text !== r.zh) h.versions.push({
			rev: n.rev,
			author,
			source: "overleaf",
			before: r.zh,
			after: text,
			at: now,
			updated_at: now
		});
		this.log(id, n, h);
	}
	conflict(id, base, theirs, author, now) {
		const r = this.row(id), h = this.hist(id), c = h.conflict;
		if (c && c.theirs === theirs && c.base === base) return;
		h.conflict = {
			id: c?.id ?? now,
			base,
			theirs,
			author,
			at: c?.at ?? now
		};
		this.log(id, {
			...r,
			conflict: h.conflict.id
		}, h);
	}
	/** 已确认 Overleaf 上的文字是 text。 */
	confirm(id, text) {
		const r = this.row(id);
		if (!r) return;
		const n = { ...r };
		if (r.zh === text) delete n.base;
		else n.base = text;
		if (r.conflict) {
			const h = this.hist(id);
			delete h.conflict;
			delete n.conflict;
			this.log(id, n, h);
		} else if (n.base !== r.base) this.touch(id, n);
	}
	/** Overleaf 上新增、删除或移动了段落。 */
	arrange(ch, order, inserted, deleted, author, now) {
		const rows = /* @__PURE__ */ new Map(), items = new Map(this.layout(ch).map((i) => [i.id, i])), secs = new Set(this.sections(ch));
		for (const id of items.keys()) rows.set(id, this.row(id));
		for (const id of deleted) {
			const h = this.hist(id), r = rows.get(id);
			h.versions.push({
				rev: r.rev,
				author,
				source: "overleaf",
				before: r.zh,
				after: "",
				at: now,
				updated_at: now
			});
			this.put(P.hist(id), h);
		}
		const fresh = new Map(inserted.map((b) => [b.id, b])), layout = [];
		for (const o of order) {
			const f = fresh.get(o.id), old = items.get(o.id);
			layout.push(f ? {
				id: f.id,
				section: f.section,
				kind: f.kind,
				path: f.path,
				en: "",
				page: layout[layout.length - 1]?.page ?? null
			} : {
				...old,
				section: o.section,
				path: o.path
			});
			if (f) rows.set(o.id, {
				zh: f.zh,
				rev: 1,
				by: author,
				at: now
			});
		}
		const by = {};
		for (const s of secs) by[s] = {};
		for (const i of layout) (by[i.section] ??= {})[i.id] = rows.get(i.id);
		this.put(P.layout(ch), layout);
		for (const [s, v] of Object.entries(by)) if (JSON.stringify(this.rows(ch, s)) !== JSON.stringify(v)) this.put(P.rows(ch, s), v);
		this.index.clear();
	}
	summary(ch) {
		return this.get(P.summary(ch), () => null);
	}
	/** 全书待同步的情况。 */
	pending() {
		const r = {
			pending: 0,
			newest: 0,
			oldest: 0,
			conflicts: 0
		};
		for (const c of this.chapters()) {
			const s = this.summary(c.id);
			if (!s) continue;
			r.pending += s.pending;
			r.conflicts += s.conflicts;
			r.newest = Math.max(r.newest, s.newest);
			if (s.pending) r.oldest = Math.min(r.oldest || 1e400, s.oldest);
		}
		return r;
	}
	summarize(ch) {
		const s = {
			title: "",
			sections: [],
			by: {},
			edits: { ...this.get(P.summary(ch), () => null)?.edits },
			pending: 0,
			newest: 0,
			oldest: 0,
			conflicts: 0
		}, secs = /* @__PURE__ */ new Map();
		for (const i of this.layout(ch)) {
			const r = this.rows(ch, i.section)[i.id];
			let x = secs.get(i.section);
			if (!x) secs.set(i.section, x = {
				id: i.section,
				title: i.path.find((p) => p.t === "group")?.name ?? EXTRA[ch]?.intro ?? "本章引言",
				en: "",
				counts: {}
			});
			if (i.kind === "chapter") s.title = r.zh;
			if (i.kind === "section") {
				x.title = r.zh;
				x.en = i.en;
			}
			const st = stateOf(r);
			x.counts[st] = (x.counts[st] ?? 0) + 1;
			for (const m of r.marks ?? []) if (m[1] !== "none") {
				const b = s.by[m[0]] ??= {
					reviewed: 0,
					reviewing: 0,
					stale: 0
				};
				b[m[1] === "reviewed" && m[2] !== hash(r.zh) ? "stale" : m[1]]++;
			}
			if (r.conflict) s.conflicts++;
			else if (r.base !== void 0) {
				s.pending++;
				s.newest = Math.max(s.newest, r.at ?? 0);
				s.oldest = Math.min(s.oldest || 1e400, r.at ?? 0);
			}
		}
		s.sections = [...secs.values()].sort((a, b) => +a.id.split(".")[1] - +b.id.split(".")[1]);
		return s;
	}
	/** 重新计算有改动的章节的统计。 */
	settled = false;
	settle() {
		if (this.settled) return;
		this.settled = true;
		const chs = new Set([...this.out.keys()].map((p) => /^ch(\d\d)\//.exec(p)?.[1]).filter(Boolean).map(Number));
		for (const ch of chs) {
			const s = this.summarize(ch);
			for (const [p, v] of this.out) if (p.startsWith(`${dir(ch)}/history/`)) {
				const was = this.read(p), n = {};
				for (const x of v.versions) if (x.source !== "overleaf") n[x.author] = (n[x.author] ?? 0) + 1;
				if (was) {
					for (const x of JSON.parse(was).versions) if (x.source !== "overleaf") n[x.author] = (n[x.author] ?? 0) - 1;
				}
				for (const [a, k] of Object.entries(n)) if (k) s.edits[a] = (s.edits[a] ?? 0) + k;
			}
			this.put(P.summary(ch), s);
		}
	}
};
// sync/sync.ts
const env = (k, d) => process.env[k] || d || (() => {
	throw new Error(`缺少环境变量 ${k}`);
})();
const DATA = resolve(env("DATA_DIR")), REMOTE = env("OVERLEAF_REMOTE", `https://git.overleaf.com/${process.env.OVERLEAF_PROJECT_ID}`), TOKEN = process.env.OVERLEAF_TOKEN || "";
const ME = {
	name: "译稿审校平台",
	email: "review-platform@users.noreply.github.com"
};
const clean = (s) => TOKEN ? s.replaceAll(TOKEN, "***") : s, pause = (ms) => new Promise((f) => setTimeout(f, ms));
const tmp = mkdtempSync(join(tmpdir(), "overleaf-")), book = join(tmp, "repo");
const ask = join(tmp, "ask.sh");
writeFileSync(ask, "#!/bin/sh\ncase \"$1\" in Username*) echo git;; *) echo \"$OVERLEAF_TOKEN\";; esac\n", { mode: 448 });
function run(cwd, a, extra = {}) {
	try {
		return execFileSync("git", [
			"-c",
			`user.name=${ME.name}`,
			"-c",
			`user.email=${ME.email}`,
			"-c",
			"core.quotepath=off",
			...a
		], {
			cwd,
			encoding: "utf8",
			maxBuffer: 64e6,
			env: {
				...process.env,
				GIT_TERMINAL_PROMPT: "0",
				...extra
			},
			stdio: [
				"ignore",
				"pipe",
				"pipe"
			],
			timeout: 12e4
		}).trim();
	} catch (e) {
		throw new Error(clean(`git ${a.find((x) => !x.startsWith("-") && !x.includes("="))} 失败：${String(e.stderr || e.message).trim().slice(-300)}`));
	}
}
const ol = (...a) => run(existsSync(book) ? book : tmp, [
	"-c",
	"credential.helper=",
	...a
], { GIT_ASKPASS: ask });
const data = (...a) => run(DATA, a);
const read = (p) => existsSync(join(DATA, p)) ? readFileSync(join(DATA, p), "utf8") : void 0;
const latest = () => {
	data("fetch", "-q", "--depth=1", "origin", "main");
	data("reset", "-q", "--hard", "FETCH_HEAD");
};
/** 提交并推送到数据仓库。被网页上的提交抢先时回到最新版本并返回 false，由调用者重新计算。 */
function save(l, message) {
	l.settle();
	const files = l.files(), names = Object.keys(files).filter((p) => files[p] !== read(p));
	if (!names.length) return true;
	for (const p of names) {
		mkdirSync(dirname(join(DATA, p)), { recursive: true });
		writeFileSync(join(DATA, p), files[p]);
	}
	const base = data("rev-parse", "HEAD");
	data("add", "--sparse", "--", ...names);
	data("commit", "-q", "-m", message);
	try {
		data("push", "-q", "origin", "HEAD:main");
		return true;
	} catch (e) {
		latest();
		if (data("rev-parse", "HEAD") === base) throw e;
		return false;
	}
}
const known = (l, ch) => l.layout(ch).map((i, ord) => {
	const r = l.row(i.id), base = r.base ?? r.zh;
	return {
		id: i.id,
		ord,
		kind: i.kind,
		section: i.section,
		path: JSON.stringify(i.path),
		zh: r.zh,
		rev: r.rev,
		synced_zh: base,
		conflict: r.conflict ?? null,
		by: r.by ?? null,
		past: () => {
			const v = l.hist(i.id).versions, k = v.map((x) => x.after).lastIndexOf(base);
			return v.slice(k + 1).map((x) => x.after);
		}
	};
});
const totals = {
	pushed: 0,
	pulled: 0,
	conflicts: 0
}, notes = [], files = {}, started = Date.now();
const url = process.env.GITHUB_RUN_ID ? `${process.env.GITHUB_SERVER_URL}/${process.env.GITHUB_REPOSITORY}/actions/runs/${process.env.GITHUB_RUN_ID}` : "";
async function main() {
	ol("clone", "-q", "--single-branch", REMOTE, book);
	for (let attempt = 1;; attempt++) {
		if (attempt > 9) throw new Error("网页上的修改很频繁，这次没有完成，稍后会自动重试");
		if (attempt > 1) {
			await pause(1500 * attempt);
			ol("fetch", "-q", "origin");
			ol("reset", "-q", "--hard", "FETCH_HEAD");
		}
		latest();
		totals.pulled = 0;
		notes.length = 0;
		const now = Date.now(), l = new Ledger(read), st = l.status(), todo = [];
		const text = (ch) => {
			const f = join(book, chapterFile(ch));
			if (!existsSync(f)) throw new Error(`Overleaf 上没有 ${chapterFile(ch)}`);
			return readFileSync(f, "utf8");
		};
		for (const { id: ch } of l.chapters()) {
			const raw = text(ch);
			if (st.files[ch]?.hash === hash$1(raw) && !l.summary(ch)?.pending) continue;
			todo.push(ch);
			const author = lastAuthor(ch, st.files[ch]?.commit), k = known(l, ch), stamp = now.toString(36), p = plan(ch, k, raw.replace(/\r\n/g, "\n"), (n) => `ch${pad2(ch)}-x${stamp}${n}`);
			if (p.layout) {
				if (p.layout.deleted.length > Math.max(20, k.length * .3)) throw new Error(`${chNo(ch)}有 ${p.layout.deleted.length} 段在 Overleaf 上消失，已暂停同步，请检查 ${chapterFile(ch)}`);
				const at = new Map([...p.layout.blocks, ...p.layout.inserted].map((b) => [b.id, b])), fix = (b) => ({
					...b,
					path: JSON.parse(b.path)
				});
				l.arrange(ch, p.ids.map((id) => fix(at.get(id))), p.layout.inserted.map(fix), p.layout.deleted, author, now);
				totals.pulled += p.layout.inserted.length + p.layout.deleted.length;
			}
			for (const i of p.inbound) l.inbound(i.id, i.text, i.theirs, author, now);
			for (const c of p.conflicts) l.conflict(c.id, c.base, c.theirs, author, now);
			for (const c of p.confirm) l.confirm(c.id, c.text);
			totals.pulled += p.inbound.length;
		}
		if (!save(l, `从 Overleaf 拉入 ${totals.pulled} 段`)) continue;
		const m = new Ledger(read), sent = [];
		for (const ch of todo) {
			const raw = text(ch), file = raw.replace(/\r\n/g, "\n"), p = plan(ch, known(m, ch), file, (n) => `new${n}`);
			if (!p.outbound.length) continue;
			const r = apply(ch, file, p, p.outbound);
			for (const x of r.rejected) notes.push(`${x.id} 未写回：${x.why}`);
			if (r.done.length) {
				writeFileSync(join(book, chapterFile(ch)), raw.includes("\r\n") ? r.text.replace(/\n/g, "\r\n") : r.text);
				sent.push({
					ch,
					items: p.outbound.filter((o) => r.done.some((d) => d.id === o.id))
				});
			}
		}
		if (sent.length) {
			const by = /* @__PURE__ */ new Map();
			for (const c of sent) for (const i of c.items) by.set(i.by || "平台", (by.get(i.by || "平台") || 0) + 1);
			ol("add", ...sent.map((c) => chapterFile(c.ch)));
			ol("commit", "-q", "-m", `审校平台：${sent.map((c) => `${chNo(c.ch)} ${c.items.length} 段`).join("，")}（${[...by].map(([n, k]) => `${n} ${k}`).join("，")}）`);
			try {
				ol("push", "-q", "origin", "HEAD");
			} catch (e) {
				if (attempt >= 5) throw e;
				continue;
			}
		}
		const commit = ol("rev-parse", "HEAD");
		for (const ch of todo) files[ch] = {
			hash: hash$1(text(ch)),
			commit
		};
		totals.pushed = sent.reduce((n, c) => n + c.items.length, 0);
		await finish("ok", sent.flatMap((c) => c.items));
		const left = new Ledger(read).pending();
		if (left.pending && left.newest >= now && attempt < 7) continue;
		return;
	}
}
/** 写入同步结果。期间网页上又有新修改也没关系：重新读取后再登记。 */
async function finish(status, items, message = "") {
	for (let k = 0; k < 12; k++) {
		const l = new Ledger(read), s = l.status(), now = Date.now();
		for (const i of items) l.confirm(i.id, i.text);
		l.settle();
		totals.conflicts = l.pending().conflicts;
		message ||= notes.join("；");
		const bad = status === "error" || notes.length > 0, state = bad ? "error" : "ok", last = s.runs[0], idle = !bad && !totals.pushed && !totals.pulled;
		const runs = [{
			started_at: started,
			finished_at: now,
			status: state,
			...totals,
			message,
			url
		}, ...idle && last && last.status === "ok" && !last.pushed && !last.pulled ? s.runs.slice(1) : s.runs].slice(0, 30);
		l.put(P.status, {
			...NEVER,
			...s,
			finished: now,
			status: state,
			fails: bad ? s.fails + 1 : 0,
			message,
			url,
			files: {
				...s.files,
				...files
			},
			runs
		});
		if (save(l, bad ? "同步失败" : `同步完成：写回 ${totals.pushed} 段，拉入 ${totals.pulled} 段`)) return;
		await pause(400 * (k + 1));
	}
	throw new Error("无法登记同步结果，下次同步时会自动核对");
}
/** Overleaf 上最近是谁改了这一章（不计平台自己的提交）。 */
function lastAuthor(ch, since) {
	let names = [];
	try {
		names = ol("log", "--format=%ae%x09%an", ...since ? [`${since}..HEAD`] : ["-5"], "--", chapterFile(ch)).split("\n").filter((l) => l && !l.startsWith(ME.email)).map((l) => l.split("	")[1]);
	} catch {}
	const u = [...new Set(names)];
	return u.length ? `Overleaf · ${u.slice(0, 2).join("、")}` : "Overleaf";
}
let failed = "";
try {
	await main();
} catch (e) {
	failed = clean(e.message);
	try {
		latest();
		await finish("error", [], failed);
	} catch (x) {
		failed += "；" + clean(x.message);
	}
} finally {
	rmSync(tmp, {
		recursive: true,
		force: true
	});
}
failed ||= notes.join("；");
console.log(failed ? `同步失败：${failed}` : `同步完成：写回 ${totals.pushed} 段，拉入 ${totals.pulled} 段，冲突 ${totals.conflicts} 处`);
process.exit(failed ? 1 : 0);
export {};
