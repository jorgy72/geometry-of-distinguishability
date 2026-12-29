"use strict";
const assert = require("node:assert/strict");
const seven = require("../web/rank.js");
const graphs = require("../checks/evidence/law_reps.json")["7"];
const population = require("../checks/examples/complement.json");

assert.equal(5040 + seven.n * (seven.prime - 1)**2 < 2**53, true);
for (let i = 2; i * i <= seven.prime; ++i) assert.notEqual(seven.prime % i, 0);
assert.equal(seven.verify(graphs), 2097152);
assert.throws(() => seven.verify([graphs[0], ...graphs.slice(0, -1)]));
assert.throws(() => seven.parse("123xyz", false));
assert.throws(() => seven.parse("", true));
assert.throws(() => seven.parse(seven.four.join(" "), true));
assert.deepEqual(seven.parse("37DDDFF,\n337ddff", true), seven.five.slice(0, 2));
assert.deepEqual(seven.nesting("37bcdff"), [true, false]);
assert.deepEqual(seven.nesting("0022aff"), [true, true]);

for (const [words, ranks, ways] of [
  [seven.four, [381,671,883,1044], [420,2520,1260,420]],
  [seven.five, [374,651,867,1034,1044], [420,630,1260,840,2520]],
  [["0000000","fffffff","fffffff"], [1,22,22], [1,1,1]],
  [["37dddff","ffddd73"], [374,374], [420,420]],
]) {
  const results = seven.run(graphs, words, () => {}, population);
  const delta = results.map(r => r.comparison.changed);
  if (words === seven.five) {
    assert.deepEqual(delta, [0,0,0,0,160]);
    const last = results.at(-1).comparison;
    assert.deepEqual(last.answer, [6,11]);
    assert.equal((Number(last.numerator) / Number(last.denominator)).toPrecision(9), "0.00690640528");
  } else if (words === seven.four) {
    assert.deepEqual(delta, [174,186,176,0]);
    assert.deepEqual(results[1].comparison.answer, [12,9]);
  } else {
    assert.ok(delta.every(x => x === 0));
  }
  assert.deepEqual(results.map(r => r.rank), ranks);
  assert.deepEqual(results.map(r => r.ways), ways);
  console.log("Checked cumulative ranks", ranks.join(", "));
}

const invalid = population.slice();
invalid[0] = population[1];
assert.throws(() => seven.run(graphs, ["0000000"], () => {}, invalid), /distinct types/);
invalid[0] = [population[0][0], "0"];
assert.throws(() => seven.run(graphs, ["0000000"], () => {}, invalid), /ticket weight/);
invalid[0] = [population[0][0], (BigInt(population[0][1]) + 1n).toString()];
assert.throws(() => seven.run(graphs, ["0000000"], () => {}, invalid), /edge-count/);
console.log("Checked the complement example and rejected corrupted weights.");
