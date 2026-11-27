// Fast drop-in for makefun-diff 1.0.0, written fresh from the competition spec.
//
// For each input { old, new } returns makefun-diff's patch as one string:
//   makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I
//   @ os ol ns nl            (one hunk header per hunk)
//   = / - / + <line>         (kept / deleted / inserted lines)
// A line that ends its text with no newline is written with one and followed
// by a line `%`. Identical texts are the header line alone.
//
// Algorithm (per spec): split on \n only (\r stays part of a line; a last
// line with no \n is a line too; two lines are equal only with the same code
// units, newline included). Keep the common prefix, then the common suffix
// of what is left. Between them, Myers's greedy search: on each diagonal the
// path reaching furthest into the old text wins, and when a deletion and an
// insertion reach the same point the deletion's is taken; no edge diagonal is
// pruned; every run of equal lines is followed as far as it goes; the first
// path to reach both ends is the script. Each change run lists its deletions
// before its insertions, shows up to 3 kept lines before and after it, and
// two runs at most 6 kept lines apart share a hunk.
//
// Speed: lines are hashed once to 32-bit ints so the Myers inner loop
// compares ints (a string compare verifies a hash match, so equality stays
// exact), V is kept in compact Int32Arrays with the full history for an
// exact backtrack, and the patch is built with one array join.

/** Split a text into lines, each keeping its trailing \n (except possibly the last). */
function splitLines(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      if (start < text.length) lines.push(text.slice(start));
      return lines;
    }
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
}

/** One 32-bit hash per line (djb2-style). Equal hashes are verified by string compare. */
function hashLines(lines) {
  const h = new Int32Array(lines.length);
  for (let i = 0; i < lines.length; i++) {
    const s = lines[i];
    let x = 5381;
    for (let j = 0; j < s.length; j++) x = (((x << 5) + x + s.charCodeAt(j)) | 0);
    h[i] = x;
  }
  return h;
}

/**
 * Myers greedy search over the middle sections A[base .. base+n) and
 * B[base .. base+m), returning the edit ops as an Int8Array: 0 keep,
 * 1 delete (an old line), 2 insert (a new line).
 */
function myers(ha, hb, A, B, base, n, m) {
  if (n === 0 && m === 0) return new Int8Array(0);

  // vs[d] is the furthest x per diagonal k = -d, -d+2, ..., d, stored at
  // index (k + d) / 2, so vs[d] has length d + 1.
  const vs = [];
  let D = -1;
  let kWin = 0;

  // d = 0: the point (0, 0), then its snake.
  {
    const v0 = new Int32Array(1);
    let x = 0;
    let y = 0;
    while (x < n && y < m && ha[base + x] === hb[base + y] && A[base + x] === B[base + y]) { x++; y++; }
    v0[0] = x;
    vs.push(v0);
    if (x === n && y === m) { D = 0; kWin = 0; }
  }

  for (let d = 1; D < 0; d++) {
    const vp = vs[d - 1];
    const vc = new Int32Array(d + 1);
    for (let i = 0; i <= d; i++) {
      const k = 2 * i - d;
      let x;
      if (i === 0) {
        x = vp[0]; // k === -d: only the insertion is possible.
      } else if (i === d) {
        x = vp[d - 1] + 1; // k === d: only the deletion is possible.
      } else {
        // Deletion reaches vp[i-1] + 1, insertion reaches vp[i]; on a tie
        // the deletion wins, so the insertion is taken only when strictly further.
        const a = vp[i - 1];
        const b = vp[i];
        x = b > a + 1 ? b : a + 1;
      }
      let y = x - k;
      while (x < n && y < m && ha[base + x] === hb[base + y] && A[base + x] === B[base + y]) { x++; y++; }
      vc[i] = x;
      if (x >= n && y >= m) { D = d; kWin = k; break; }
    }
    vs.push(vc);
  }

  // Backtrack from (n, m) at depth D, undoing one edit per depth using the
  // same tie-break, and collecting the ops in reverse.
  const rev = [];
  let x = n;
  let y = m;
  let d = D;
  let k = kWin;
  while (d > 0) {
    const vp = vs[d - 1];
    const i = (k + d) >> 1;
    let xStart;
    let isDel;
    if (k === -d) {
      xStart = vp[i];
      isDel = false;
    } else if (k === d) {
      xStart = vp[i - 1] + 1;
      isDel = true;
    } else {
      const a = vp[i - 1];
      const b = vp[i];
      if (b > a + 1) { xStart = b; isDel = false; }
      else { xStart = a + 1; isDel = true; }
    }
    const yStart = xStart - k;
    for (let t = x - 1; t >= xStart; t--) rev.push(0);
    if (isDel) {
      rev.push(1);
      x = xStart - 1;
      y = yStart;
      k--;
    } else {
      rev.push(2);
      x = xStart;
      y = yStart - 1;
      k++;
    }
    d--;
  }
  for (let t = x - 1; t >= 0; t--) rev.push(0);
  rev.reverse();
  return Int8Array.from(rev);
}

export function run(input) {
  const oldText = input.old;
  const newText = input.new;
  const A = splitLines(oldText);
  const B = splitLines(newText);
  const N = A.length;
  const M = B.length;
  const ha = hashLines(A);
  const hb = hashLines(B);
  const eq = (i, j) => ha[i] === hb[j] && A[i] === B[j];

  // Common prefix, then common suffix of the lines left.
  let p = 0;
  const pMax = N < M ? N : M;
  while (p < pMax && eq(p, p)) p++;
  let s = 0;
  const sMaxN = N - p;
  const sMaxM = M - p;
  const sMax = sMaxN < sMaxM ? sMaxN : sMaxM;
  while (s < sMax && eq(N - 1 - s, M - 1 - s)) s++;

  const n = N - p - s;
  const m = M - p - s;
  const midOps = myers(ha, hb, A, B, p, n, m);

  // Collect the change runs over the whole text: p kept lines, the middle
  // ops, s kept lines. A run's dels/inss keep their own order; the patch
  // lists a run's deletions before its insertions.
  const runs = [];
  let deleted = 0;
  let inserted = 0;
  let oi = p;
  let ni = p;
  for (let t = 0; t < midOps.length; t++) {
    const op = midOps[t];
    if (op === 0) { oi++; ni++; continue; }
    const run = { o0: oi, n0: ni, dels: [], inss: [] };
    while (t < midOps.length && midOps[t] !== 0) {
      if (midOps[t] === 1) { run.dels.push(oi); oi++; deleted++; }
      else { run.inss.push(ni); ni++; inserted++; }
      t++;
    }
    t--; // the outer for loop's t++ lands on the kept line (or the end).
    run.o1 = oi;
    run.n1 = ni;
    runs.push(run);
  }

  // Group runs into hunks: runs at most 6 kept lines apart share a hunk.
  const hunks = [];
  for (const run of runs) {
    const last = hunks[hunks.length - 1];
    if (last && run.o0 - last.o1 <= 6) {
      last.runs.push(run);
      last.o1 = run.o1;
      last.n1 = run.n1;
    } else {
      hunks.push({ runs: [run], o0: run.o0, n0: run.n0, o1: run.o1, n1: run.n1 });
    }
  }

  const oldBare = oldText.length > 0 && !oldText.endsWith('\n');
  const newBare = newText.length > 0 && !newText.endsWith('\n');
  const out = [];
  out.push(`makefun-diff/1 old=${N} new=${M} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`);
  for (const h of hunks) {
    const oLo = h.o0 - 3 < 0 ? 0 : h.o0 - 3;
    const oHi = h.o1 + 3 > N ? N : h.o1 + 3;
    const nLo = h.n0 - (h.o0 - oLo);
    const nHi = h.n1 + (oHi - h.o1);
    out.push(`@ ${oLo + 1} ${oHi - oLo} ${nLo + 1} ${nHi - nLo}\n`);
    let o = oLo;
    let nw = nLo;
    for (const run of h.runs) {
      while (o < run.o0) {
        const line = A[o];
        // A kept line is the last line of both texts exactly when it is the
        // last old line and the old text ends bare (its equal new line is
        // then the last new line too).
        out.push(o === N - 1 && oldBare ? `=${line}\n%\n` : `=${line}`);
        o++;
        nw++;
      }
      for (const idx of run.dels) {
        const line = A[idx];
        out.push(idx === N - 1 && oldBare ? `-${line}\n%\n` : `-${line}`);
      }
      for (const idx of run.inss) {
        const line = B[idx];
        out.push(idx === M - 1 && newBare ? `+${line}\n%\n` : `+${line}`);
      }
      // Advance past the run: the keeps before the next run (or the hunk's
      // trailing context) start after its deleted/inserted lines.
      o = run.o1;
      nw = run.n1;
    }
    while (o < oHi) {
      const line = A[o];
      out.push(o === N - 1 && oldBare ? `=${line}\n%\n` : `=${line}`);
      o++;
      nw++;
    }
  }
  return out.join('');
}
