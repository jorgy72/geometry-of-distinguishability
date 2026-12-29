/* Exact one-prime rank test on seven vertices. No network or library dependencies. */
"use strict";
const Seven = (() => {
  const prime = 65521, n = 1044;
  const four = ["337dfff", "37bcdff", "377cdff", "37dddff"];
  const five = ["37dddff", "337ddff", "337cdff", "357cfff", "347cdff"];
  const design1 = ["17ccfff", "337ddff", "377cdff", "37dddff"];
  const design2 = ["337cdff", "337dfff", "377cdff", "377ddff"];
  const digits = word => Array.from(word, d => parseInt(d, 16));
  const edge = (i, j) => (i > j ? i * (i - 1) / 2 + j : j * (j - 1) / 2 + i);

  function check(b, message) {
    if (!b) throw new Error(message);
  }

  function nesting(word) {
    return [0, 2].map(offset => {
      const roles = digits(word).map(d => (d >> offset) & 3);
      return !(roles.includes(1) && roles.includes(2));
    });
  }

  function parse(text, strict) {
    const words = text.trim().toLowerCase().split(/[\s,]+/);
    check(words.length >= 1 && words.length <= 5, "Use one to five words.");
    for (let i = 0; i < words.length; ++i) {
      const word = words[i];
      check(/^[0-9a-f]{7}$/.test(word), "Word " + (i + 1) + " needs seven hexadecimal digits.");
      if (strict) nesting(word).forEach((ok, q) => {
        check(ok, "Word " + (i + 1) + ", question " + (q + 1) +
              " has two sets that are not nested. Change the word or allow unrestricted questions.");
      });
    }
    return words;
  }

  // Visit each distinct assignment, including repetitions of digits but no
  // repeated assignments. A word and any permutation of it yield the same block.
  function permute(values, visit) {
    const a = values.slice().sort((x, y) => x - y);
    for (;;) {
      visit(a);
      let i = a.length - 2;
      while (i >= 0 && a[i] >= a[i+1]) --i;
      if (i < 0) return;
      let j = a.length - 1;
      while (a[j] <= a[i]) --j;
      [a[i], a[j]] = [a[j], a[i]];
      for (let x = i + 1, y = a.length - 1; x < y; ++x, --y) {
        [a[x], a[y]] = [a[y], a[x]];
      }
    }
  }

  // Each representative must be the least mask in its full orbit.
  // Distinct minima give disjoint orbits. The orbit sizes must sum to 2^21.
  function verify(graphs, complements = null) {
    check(graphs.length === n, "Bad list of graph types.");
    const action = Array.from({length: 21}, () => new Uint32Array(5040));
    let h = 0;
    permute([0,1,2,3,4,5,6], v => {
      for (let j = 1; j < 7; ++j) for (let i = 0; i < j; ++i) {
        action[edge(i,j)][h] = 1 << edge(v[i],v[j]);
      }
      ++h;
    });
    check(h === 5040, "Incorrect permutation count.");
    let last = -1, total = 0;
    const images = new Uint32Array(h);
    for (const mask of graphs) {
      check(Number.isInteger(mask) && last < mask && mask < (1 << 21), "Invalid graph mask.");
      images.fill(0);
      for (let i = 0; i < 21; ++i) if (mask & (1 << i)) {
        const act = action[i];
        for (let j = 0; j < h; ++j) images[j] |= act[j];
      }
      let aut = 0, max = 0;
      for (let j = 0; j < h; ++j) {
        if (images[j] < mask) throw new Error("Graph representative is not minimal.");
        if (images[j] === mask) ++aut;
        if (images[j] > max) max = images[j];
      }
      check(aut > 0 && h % aut === 0, "Incorrect stabilizer.");
      total += h / aut;
      // Complement reverses the ordering of 21-bit masks.
      if (complements) complements.set(mask, ((1 << 21) - 1) ^ max);
      last = mask;
    }
    check(total === 1 << 21, "Graph list is incomplete.");
    return total;
  }

  function induced(graphs) {
    const bits = new Uint8Array(128);
    const table = new Uint8Array(128 * n);
    for (let s = 1; s < 128; ++s) bits[s] = 1 + bits[s & (s - 1)];
    graphs.forEach((g, col) => {
      const adj = new Uint8Array(7);
      for (let j = 1; j < 7; ++j) for (let i = 0; i < j; ++i) if (g & (1 << edge(i,j))) {
        adj[i] |= 1 << j;
        adj[j] |= 1 << i;
      }
      for (let s = 1; s < 128; ++s) {
        const v = 31 - Math.clz32(s & -s);
        table[n * s + col] = table[n * (s & (s - 1)) + col] + bits[adj[v] & s];
      }
    });
    return table;
  }

  function block(word, e) {
    // Scores range from 0 through 42. There are at most 5040 assignments.
    const matrix = new Uint16Array(43 * 43 * n);
    const used = new Uint8Array(43 * 43);
    let ways = 0;
    permute(digits(word), v => {
      ++ways;
      let p = 0, q = 0, u = 0, w = 0;
      for (let j = 0; j < 7; ++j) {
        if (v[j] & 1) p |= 1 << j;
        if (v[j] & 2) q |= 1 << j;
        if (v[j] & 4) u |= 1 << j;
        if (v[j] & 8) w |= 1 << j;
      }
      const a = (p|q)*n, b = (p&q)*n, c = (p&~q)*n, d = (q&~p)*n;
      const f = (u|w)*n, h = (u&w)*n, i = (u&~w)*n, j = (w&~u)*n;
      for (let k = 0; k < n; ++k) {
        const x = e[a+k] + e[b+k] - e[c+k] - e[d+k];
        const y = e[f+k] + e[h+k] - e[i+k] - e[j+k];
        const row = x * 43 + y;
        used[row] = 1;
        ++matrix[n * row + k];
      }
    });
    check(ways <= 5040 && ways > 0, "Incorrect assignment count.");
    const sums = new Uint16Array(n);
    const rows = [], keys = [];
    for (let i = 0; i < used.length; ++i) if (used[i]) {
      const row = matrix.subarray(i * n, i * n + n);
      for (let k = 0; k < n; ++k) sums[k] += row[k];
      rows.push(row);
      keys.push([Math.floor(i / 43), i % 43]);
    }
    check(sums.every(v => v === ways), "An answer histogram lost mass.");
    return {ways, rows, keys};
  }

  function inverse(a) {
    let b = a, out = 1;
    for (let t = prime - 2; t > 0; t >>= 1) {
      if (t & 1) out = (out * b) % prime;
      b = (b * b) % prime;
    }
    check(out * a % prime === 1, "Invalid pivot.");
    return out;
  }

  function independent(row, basis) {
    // All operations here are exact integers. Each temporary coordinate is
    // at most 5040 + 1044*(65521-1)^2 < 2^53, even with delayed reduction.
    const r = Float64Array.from(row);
    for (let j = 0; j < n; ++j) {
      const v = r[j] % prime;
      if (!v) continue;
      const pivot = basis[j];
      if (pivot) {
        const factor = prime - v;
        for (let k = j + 1; k < n; ++k) r[k] += factor * pivot[k];
      } else {
        const inv = inverse(v);
        const p = new Uint16Array(n);
        p[j] = 1;
        for (let k = j + 1; k < n; ++k) p[k] = ((r[k] % prime) * inv) % prime;
        basis[j] = p;
        return 1;
      }
    }
    return 0;
  }

  // The two fixed populations are obtained by complementing each other's graphs.
  // Use exact BigInt ticket counts. No modular reduction enters this comparison.
  function population(graphs, complements, data) {
    const pos = new Map(graphs.map((g, i) => [g, i]));
    const used = new Set();
    const entries = [];
    const edges = Array(22).fill(0n);
    let total = 0n;
    check(data.length === 307, "Bad population size.");
    for (const [g, decimal] of data) {
      const h = complements.get(g);
      check(pos.has(g) && pos.has(h) && g !== h && !used.has(g) && !used.has(h),
            "Graphs in the two populations must have distinct types.");
      used.add(g);
      used.add(h);
      check(typeof decimal === "string" && /^[1-9][0-9]*$/.test(decimal), "Bad ticket weight.");
      const weight = BigInt(decimal);
      let e = 0;
      for (let r = g; r; r &= r - 1) ++e;
      edges[e] += weight;
      edges[21 - e] -= weight;
      total += weight;
      entries.push([pos.get(g), pos.get(h), weight]);
    }
    check(edges.every(x => x === 0n), "The edge-count distributions changed.");
    return {entries, total};
  }

  // Fair mixtures of two nine-edge graph types per side. The two
  // degree-two vertices with the same neighbors occur only in 102188.
  function smallPopulation(graphs) {
    const entries = [[104108,102188], [106280,106208]].map(([a,b]) =>
      [graphs.indexOf(a),graphs.indexOf(b),1n]);
    check(entries.every(([a,b]) => a >= 0 && b >= 0), "Missing a graph in the twin example.");
    return {entries, total: 2n};
  }

  function compare({keys, rows, ways}, {entries, total}) {
    let changed = 0, peak = 0n, answer = null, positive = 0n, balance = 0n;
    for (let r = 0; r < rows.length; ++r) {
      const row = rows[r];
      let delta = 0n;
      for (const [a, b, w] of entries) {
        const d = row[a] - row[b];
        if (d) delta += BigInt(d) * w;
      }
      balance += delta;
      if (!delta) continue;
      ++changed;
      if (delta > 0n) positive += delta;
      const gap = delta > 0n ? delta : -delta;
      if (gap > peak) {
        peak = gap;
        answer = keys[r];
      }
    }
    const mass = total * BigInt(ways);
    check(balance === 0n && positive <= mass, "The population comparison lost mass.");
    // Decimal formatting happens only after the exact equality decisions.
    return {changed, answer, numerator: positive.toString(), denominator: mass.toString()};
  }

  function run(graphs, words, onStep = () => {}, sample = null) {
    check(Number.isSafeInteger(5040 + n*(prime-1)**2), "Unsupported integer bound.");
    const complements = new Map();
    verify(graphs, complements);
    const pair = sample ? population(graphs, complements, sample) : null;
    const twins = smallPopulation(graphs);
    const table = induced(graphs);
    const basis = new Array(n);
    let rank = 0;
    const results = [];
    for (const word of words) {
      const counts = block(word, table);
      const {ways, rows} = counts;
      for (const row of rows) {
        if (rank === n) break;
        rank += independent(row, basis);
      }
      const result = {word, ways, bins: rows.length, rank};
      if (pair) result.comparison = compare(counts, pair);
      results.push(result);
      result.twins = compare(counts, twins);
      onStep(result);
    }
    return results;
  }

  return {prime, n, four, five, design1, design2, parse, nesting, verify, run};
})();
if (typeof module !== "undefined" && module.exports) module.exports = Seven;
