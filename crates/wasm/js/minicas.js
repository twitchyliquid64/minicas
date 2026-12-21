// minicas in JavaScript: loads the WebAssembly module built from
// crates/wasm and wraps what it exports.
//
//   import { load } from "./minicas.js";
//
//   const mc = await load();
//   const report = mc.describe("2x + 3x - 1/2 + 1/2");
//   report.simplified.text;          // "5x"
//   report.variables;                // ["x"]
//   report.tree;                     // { kind: "binary", label: "+", children: [...] }
//
//   mc.describe("a*x + b*x").factored.text; // "(a + b) * x"
//   mc.describe("(x + 1) * (x - 1)").expanded.text; // "pow(x, 2) - 1"
//
//   mc.evaluate("x * y", "x = 3, y = 1/2").values[0];
//                                    // { text: "3/2", approx: 1.5 }
//   mc.evaluate("x - 2y", "x = 1..2, y = 5").intervals[0];
//                                    // { low: { text: "-9", ... }, high: { text: "-8", ... } }
//
//   mc.rearrange("y = 3x + 2", "x").result; // "(y - 2) / 3"
//
// minicas.d.ts declares the type of each report. This file runs in a
// browser and in Node. In Node, give `load` the bytes of the module.

/** The default URL of the module, in the directory of this file. */
const BESIDE = new URL("minicas.wasm", import.meta.url);

/** The size in bytes of the length prefix of a result. */
const HEADER = 4;

/**
 * The error when minicas cannot read or process an input. `part` says
 * which input or step failed: `"expression"`, `"variables"`,
 * `"evaluation"`, `"equation"`, `"target"` or `"rearrangement"`.
 */
export class MinicasError extends Error {
  /** @param {{part: string, message: string, kind?: string}} error */
  constructor(error) {
    super(error.message);
    this.name = "MinicasError";
    /** The input or step that failed. */
    this.part = error.part;
    /**
     * For a parse error, the kind of error: `"syntax"`, `"trailing"`,
     * `"operator"`, `"number"` or `"embedding"`. Otherwise undefined.
     */
    this.kind = error.kind;
  }
}

/** The functions of the module. Make one with `load`. */
export class Minicas {
  #exports;
  #encoder = new TextEncoder();
  #decoder = new TextDecoder();

  /** @param {WebAssembly.Instance} instance */
  constructor(instance) {
    this.#exports = instance.exports;
  }

  /**
   * Parses an expression and returns a report on it: its type, its
   * variables, its tree, its simplified, factorised and expanded forms,
   * the result of constant folding, and the values of a constant expression.
   *
   * @param {string} input The expression: `2x + 3x`.
   * @returns {import("./minicas.d.ts").Description}
   * @throws {MinicasError} If `input` is not an expression.
   */
  describe(input) {
    return this.#check(this.#call("mc_describe", input));
  }

  /**
   * Evaluates an expression with values for its variables. A value
   * `low..high` is an interval: the evaluation then uses interval
   * arithmetic and returns intervals.
   *
   * @param {string} input The expression: `x * y`.
   * @param {string} assignments The values: `x = 3, y = 1/2`. A comma, a
   *   semicolon or a new line separates them.
   * @returns {import("./minicas.d.ts").Evaluation}
   * @throws {MinicasError} If an input cannot be read or the evaluation
   *   fails.
   */
  evaluate(input, assignments) {
    return this.#check(this.#call("mc_evaluate", input, assignments));
  }

  /**
   * Rearranges an equation to make a variable its subject.
   *
   * @param {string} equation The equation: `y = 3x + 2`.
   * @param {string} target The name of the variable: `x`.
   * @returns {import("./minicas.d.ts").Rearrangement}
   * @throws {MinicasError} If an input cannot be read or the equation
   *   cannot be rearranged.
   */
  rearrange(equation, target) {
    return this.#check(this.#call("mc_rearrange", equation, target));
  }

  /** Returns the report, or throws its error. */
  #check(report) {
    if (!report.ok) {
      throw new MinicasError(report.error);
    }
    return report;
  }

  /**
   * Copies each string into the module's memory, calls the function with
   * a pointer and a length for each string, and returns the parsed JSON
   * of the result. Frees all memory that the call used.
   */
  #call(name, ...strings) {
    const { mc_alloc, mc_free } = this.#exports;
    const inputs = strings.map((text) => {
      const bytes = this.#encoder.encode(text);
      const ptr = mc_alloc(bytes.length);
      // Get the buffer after the allocation: an allocation can grow the
      // memory, which replaces the buffer.
      new Uint8Array(this.#exports.memory.buffer, ptr, bytes.length).set(bytes);
      return [ptr, bytes.length];
    });
    try {
      return this.#take(this.#exports[name](...inputs.flat()));
    } finally {
      for (const [ptr, length] of inputs) {
        mc_free(ptr, length);
      }
    }
  }

  /** Reads the JSON of a result and frees the result. */
  #take(output) {
    const { memory, mc_free } = this.#exports;
    const length = new DataView(memory.buffer).getUint32(output, true);
    try {
      const json = new Uint8Array(memory.buffer, output + HEADER, length);
      return JSON.parse(this.#decoder.decode(json));
    } finally {
      mc_free(output, HEADER + length);
    }
  }
}

/**
 * Loads the module.
 *
 * @param {string | URL | Response | Promise<Response> | BufferSource | WebAssembly.Module} [source]
 *   The module: its URL, a response that fetches it, its bytes, or the
 *   compiled module. If `source` is not given, `load` fetches
 *   `minicas.wasm` from the directory of this file.
 * @returns {Promise<Minicas>}
 */
export async function load(source = BESIDE) {
  source = await source;
  if (typeof source === "string" || source instanceof URL) {
    source = await fetch(source);
  }
  let instance;
  if (source instanceof WebAssembly.Module) {
    instance = await WebAssembly.instantiate(source, {});
  } else if (typeof Response !== "undefined" && source instanceof Response) {
    if (!source.ok) {
      throw new Error(`cannot fetch ${source.url}: ${source.status} ${source.statusText}`);
    }
    // Streaming compilation requires the MIME type application/wasm. If
    // the server sends a different type, read the whole response, then
    // compile it.
    const wasm = (source.headers.get("Content-Type") ?? "").startsWith("application/wasm");
    ({ instance } = wasm
      ? await WebAssembly.instantiateStreaming(source, {})
      : await WebAssembly.instantiate(await source.arrayBuffer(), {}));
  } else {
    ({ instance } = await WebAssembly.instantiate(source, {}));
  }
  return new Minicas(instance);
}
