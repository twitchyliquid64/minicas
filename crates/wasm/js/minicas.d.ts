// The types of the reports of minicas.js.

/** A value: its exact text, and the nearest number for a rational value. */
export interface Value {
  /** The exact value: `3/2`, `-4`, `true` or the name of a variant. */
  text: string;
  /**
   * The nearest number to a rational value. Null for a boolean value and
   * for a variant of an enumeration.
   */
  approx: number | null;
}

/** A node of the tree of an expression. */
export interface TreeNode {
  kind:
    | "constant"
    | "variable"
    | "unary"
    | "binary"
    | "piecewise"
    | "branch"
    | "embedding"
    | "entry";
  /**
   * The value of a constant, the name of a variable, the operator of an
   * operation, `piecewise`, `if` or `otherwise` for a branch, the name of
   * the selector of an embedding, or the name of the variant of an entry.
   */
  label: string;
  /**
   * The operands. The children of an `if` branch are its value, then its
   * condition. The children of an embedding are its entries. The child of
   * an entry is its expression.
   */
  children: TreeNode[];
}

/** The result of a simplification: the text, or the error. */
export type Simplified = { text: string } | { error: string };

/** The report of `Minicas.describe`. */
export interface Description {
  ok: true;
  /** The expression, as minicas prints it. */
  input: string;
  /**
   * The type of the expression: `rational`, `bool` or the text of an
   * enumeration type such as `enum {Yes, No}`. Null if it is not known.
   */
  type: string | null;
  /** The message of the type error, or null. */
  typeError: string | null;
  /**
   * The names of the variables, in alphabetical order. The selector of an
   * embedding is a variable.
   */
  variables: string[];
  tree: TreeNode;
  /** The result of the default simplification rules. */
  simplified: Simplified;
  /** The result of all rules, which include the factorisation rules. */
  factored: Simplified;
  /** The result of the expansion, which multiplies out the products of sums. */
  expanded: Simplified;
  /** The result of constant folding, and the error of each constant subexpression with no value. */
  folded: { text: string; errors: string[] };
  /** The values of an expression with no variables. Null if it has variables. */
  values: Value[] | null;
  /** The message of the evaluation error of an expression with no variables, or null. */
  valueError: string | null;
}

/** The report of `Minicas.evaluate`. */
export type Evaluation =
  | { ok: true; mode: "values"; values: Value[] }
  | { ok: true; mode: "intervals"; intervals: { low: Value; high: Value }[] };

/** The report of `Minicas.rearrange`. */
export interface Rearrangement {
  ok: true;
  /** The name of the variable. */
  subject: string;
  /** The expression for the variable. */
  result: string;
  /** The expression after simplification, or null if the simplification fails. */
  simplified: string | null;
}
