use nom::{
    IResult, Parser,
    branch::alt,
    bytes::complete::{tag, take_while1},
    character::complete::{digit1, multispace0, multispace1},
    combinator::{fail, map, map_res, verify},
    multi::{many0, separated_list1},
    sequence::{delimited, preceded, separated_pair},
};
use nom_language::precedence::precedence;
use nom_language::precedence::{Assoc, Operation, binary_op, unary_op};

#[derive(Clone, Debug, PartialEq)]
pub enum ParseNode<'a> {
    /// An integer: its decimal digits. The digits can give a value of any
    /// size.
    Int(&'a str),
    /// A decimal number: the digits before the point and the digits after
    /// the point.
    Decimal(&'a str, &'a str),
    Bool(bool),
    Ident(String),
    /// An identifier after an integer coefficient: the decimal digits of
    /// the coefficient and the identifier.
    IdentWithCoefficient(&'a str, String),
    Unary {
        op: &'a str,
        operand: Box<ParseNode<'a>>,
    },
    Abs(Box<ParseNode<'a>>),
    Sin(Box<ParseNode<'a>>),
    Cos(Box<ParseNode<'a>>),
    Pow(Box<ParseNode<'a>>, Box<ParseNode<'a>>),
    Root(Box<ParseNode<'a>>, Box<ParseNode<'a>>),
    Min(Box<ParseNode<'a>>, Box<ParseNode<'a>>),
    Max(Box<ParseNode<'a>>, Box<ParseNode<'a>>),
    Rem(Box<ParseNode<'a>>, Box<ParseNode<'a>>),
    Binary {
        op: &'a str,
        lhs: Box<ParseNode<'a>>,
        rhs: Box<ParseNode<'a>>,
    },
    Piecewise {
        arms: Vec<(Box<ParseNode<'a>>, Box<ParseNode<'a>>)>,
        otherwise: Box<ParseNode<'a>>,
    },
    /// An embedding: the identifier of the selector, then the variant name
    /// and the expression of each entry.
    Embed {
        selector: String,
        entries: Vec<(&'a str, ParseNode<'a>)>,
    },
}

/// Parses an identifier: a letter or `_`, then letters, digits and `_`. An
/// identifier is the name of a variable or the name of a variant.
fn identifier(i: &str) -> IResult<&str, &str> {
    verify(
        take_while1(|c: char| c.is_ascii_alphanumeric() || c == '_'),
        |name: &str| !name.starts_with(|c: char| c.is_ascii_digit()),
    )
    .parse(i)
}

/// Parses an identifier that starts with a letter. An identifier after an
/// integer coefficient must start with a letter, because `2_x` is not a
/// clear multiplication.
fn identifier_after_coefficient(i: &str) -> IResult<&str, &str> {
    verify(identifier, |name: &str| !name.starts_with('_')).parse(i)
}

/// Parses the table of an embedding: `[Name: expression, ...]`.
fn embed_table(i: &str) -> IResult<&str, Vec<(&str, ParseNode<'_>)>> {
    delimited(
        tag("["),
        separated_list1(
            (multispace0, tag(",")),
            separated_pair(
                preceded(multispace0, identifier),
                (multispace0, tag(":")),
                parser,
            ),
        ),
        (multispace0, tag("]")),
    )
    .parse(i)
}

pub fn parse(i: &str) -> IResult<&str, ParseNode<'_>> {
    parser(i)
}

fn parser(i: &str) -> IResult<&str, ParseNode<'_>> {
    precedence(
        unary_op(1, preceded(multispace0, tag("-"))),
        fail(),
        preceded(
            multispace0,
            alt((
                binary_op(2, Assoc::Left, tag("*")),
                binary_op(2, Assoc::Left, tag("/")),
                binary_op(3, Assoc::Left, tag("+")),
                binary_op(3, Assoc::Left, tag("-")),
                binary_op(3, Assoc::Left, tag("±")),
                binary_op(4, Assoc::Left, tag("==")),
                binary_op(4, Assoc::Left, tag(">=")),
                binary_op(4, Assoc::Left, tag(">")),
                binary_op(4, Assoc::Left, tag("<=")),
                binary_op(4, Assoc::Left, tag("<")),
            )),
        ),
        alt((
            map(
                preceded(multispace0, (digit1, tag("."), digit1)),
                |(major, _dot, minor): (&str, &str, &str)| ParseNode::Decimal(major, minor),
            ),
            map(
                preceded(multispace0, (digit1, identifier_after_coefficient)),
                |(co_eff, ident): (&str, &str)| {
                    ParseNode::IdentWithCoefficient(co_eff, String::from(ident))
                },
            ),
            map_res(
                preceded(multispace0, delimited(tag("|"), parser, tag("|"))),
                |n| Ok::<ParseNode<'_>, ()>(ParseNode::Abs(Box::new(n))),
            ),
            map_res(
                preceded(multispace0, delimited(tag("abs("), parser, tag(")"))),
                |n| Ok::<ParseNode<'_>, ()>(ParseNode::Abs(Box::new(n))),
            ),
            map(
                preceded(multispace0, delimited(tag("sin("), parser, tag(")"))),
                |n| ParseNode::Sin(Box::new(n)),
            ),
            map(
                preceded(multispace0, delimited(tag("cos("), parser, tag(")"))),
                |n| ParseNode::Cos(Box::new(n)),
            ),
            map_res(
                preceded(multispace0, delimited(tag("sqrt("), parser, tag(")"))),
                |n| {
                    Ok::<ParseNode<'_>, ()>(ParseNode::Root(
                        Box::new(n),
                        Box::new(ParseNode::Int("2")),
                    ))
                },
            ),
            map_res(
                preceded(
                    multispace0,
                    delimited(
                        tag("pow("),
                        separated_pair(parser, (multispace0, tag(",")), parser),
                        tag(")"),
                    ),
                ),
                |(l, r): (ParseNode, ParseNode)| {
                    Ok::<ParseNode<'_>, ()>(ParseNode::Pow(Box::new(l), Box::new(r)))
                },
            ),
            map_res(
                preceded(
                    multispace0,
                    delimited(
                        tag("root("),
                        separated_pair(parser, (multispace0, tag(",")), parser),
                        tag(")"),
                    ),
                ),
                |(l, r): (ParseNode, ParseNode)| {
                    Ok::<ParseNode<'_>, ()>(ParseNode::Root(Box::new(l), Box::new(r)))
                },
            ),
            map_res(
                preceded(
                    multispace0,
                    delimited(
                        tag("min("),
                        separated_pair(parser, (multispace0, tag(",")), parser),
                        tag(")"),
                    ),
                ),
                |(l, r): (ParseNode, ParseNode)| {
                    Ok::<ParseNode<'_>, ()>(ParseNode::Min(Box::new(l), Box::new(r)))
                },
            ),
            map_res(
                preceded(
                    multispace0,
                    delimited(
                        tag("max("),
                        separated_pair(parser, (multispace0, tag(",")), parser),
                        tag(")"),
                    ),
                ),
                |(l, r): (ParseNode, ParseNode)| {
                    Ok::<ParseNode<'_>, ()>(ParseNode::Max(Box::new(l), Box::new(r)))
                },
            ),
            map(
                preceded(
                    multispace0,
                    delimited(
                        tag("rem("),
                        separated_pair(parser, (multispace0, tag(",")), parser),
                        tag(")"),
                    ),
                ),
                |(l, r): (ParseNode, ParseNode)| ParseNode::Rem(Box::new(l), Box::new(r)),
            ),
            map(preceded(multispace0, digit1), ParseNode::Int),
            map(
                preceded(multispace0, (identifier, embed_table)),
                |(selector, entries): (&str, _)| ParseNode::Embed {
                    selector: String::from(selector),
                    entries,
                },
            ),
            // The identifiers `true` and `false` are the boolean literals.
            // A longer identifier that starts with one of them, such as
            // `true_rate`, is a variable.
            map(
                preceded(multispace0, identifier),
                |ident: &str| match ident {
                    "true" => ParseNode::Bool(true),
                    "false" => ParseNode::Bool(false),
                    _ => ParseNode::Ident(String::from(ident)),
                },
            ),
            preceded(multispace0, delimited(tag("("), parser, tag(")"))),
            map_res(
                preceded(
                    multispace0,
                    delimited(
                        tag("{"),
                        separated_pair(
                            many0(delimited(
                                multispace0,
                                separated_pair(
                                    parser,
                                    (multispace1, tag("if"), multispace1),
                                    parser,
                                ),
                                (multispace0, tag(";")),
                            )),
                            (multispace0, tag("otherwise"), multispace1),
                            parser,
                        ),
                        (multispace0, tag("}")),
                    ),
                ),
                |(arms, otherwise): (Vec<(ParseNode, ParseNode)>, ParseNode)| {
                    Ok::<ParseNode<'_>, ()>(ParseNode::Piecewise {
                        arms: arms
                            .into_iter()
                            .map(|(e, c)| (Box::new(e), Box::new(c)))
                            .collect(),
                        otherwise: Box::new(otherwise),
                    })
                },
            ),
        )),
        |op: Operation<&str, (), &str, ParseNode>| {
            use nom_language::precedence::Operation::*;
            match op {
                Prefix("-", o) => Ok(ParseNode::Unary {
                    op: "-",
                    operand: Box::new(o),
                }),
                Binary(lhs, op, rhs) => Ok(ParseNode::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                }),
                _ => Err("Invalid combination"),
            }
        },
    )(i)
}

#[test]
fn literals() {
    assert_eq!(parser("3"), Ok(("", ParseNode::Int("3"))));
    assert_eq!(parser("2.5"), Ok(("", ParseNode::Decimal("2", "5"))));
    assert_eq!(parser("true"), Ok(("", ParseNode::Bool(true))));
    assert_eq!(parser("false "), Ok((" ", ParseNode::Bool(false))));
}

#[test]
fn vars() {
    assert_eq!(parser("x"), Ok(("", ParseNode::Ident("x".into()))));
    assert_eq!(parser("ab"), Ok(("", ParseNode::Ident("ab".into()))));
    assert_eq!(
        parser("2x"),
        Ok(("", ParseNode::IdentWithCoefficient("2", "x".into())))
    );
    assert_eq!(parser("a1"), Ok(("", ParseNode::Ident("a1".into()))));
    assert_eq!(
        parser("2x11"),
        Ok(("", ParseNode::IdentWithCoefficient("2", "x11".into())))
    );
}

#[test]
fn vars_with_underscores() {
    assert_eq!(parser("x_1"), Ok(("", ParseNode::Ident("x_1".into()))));
    assert_eq!(
        parser("max_rate2_b"),
        Ok(("", ParseNode::Ident("max_rate2_b".into())))
    );
    assert_eq!(parser("_tmp"), Ok(("", ParseNode::Ident("_tmp".into()))));
    assert_eq!(
        parser("2x_1"),
        Ok(("", ParseNode::IdentWithCoefficient("2", "x_1".into())))
    );
    // An identifier after a coefficient starts with a letter.
    assert_eq!(parser("2_x"), Ok(("_x", ParseNode::Int("2"))));
    // An identifier that starts with a boolean literal is a variable.
    assert_eq!(
        parser("true_rate"),
        Ok(("", ParseNode::Ident("true_rate".into())))
    );
    assert_eq!(
        parser("a_b - c_d"),
        Ok((
            "",
            ParseNode::Binary {
                op: "-",
                lhs: Box::new(ParseNode::Ident("a_b".into())),
                rhs: Box::new(ParseNode::Ident("c_d".into())),
            }
        ))
    );
}

#[test]
fn abs() {
    assert_eq!(
        parser("|3|"),
        Ok(("", ParseNode::Abs(Box::new(ParseNode::Int("3")))))
    );
    assert_eq!(
        parser("abs(2)"),
        Ok(("", ParseNode::Abs(Box::new(ParseNode::Int("2")))))
    );
}

#[test]
fn sin_and_cos() {
    assert_eq!(
        parser("sin(3)"),
        Ok(("", ParseNode::Sin(Box::new(ParseNode::Int("3")))))
    );
    assert_eq!(
        parser("cos(x)"),
        Ok(("", ParseNode::Cos(Box::new(ParseNode::Ident("x".into())))))
    );
    // A name with no parenthesis after it is a variable.
    assert_eq!(parser("sin"), Ok(("", ParseNode::Ident("sin".into()))));
}

#[test]
fn rem() {
    assert_eq!(
        parser("rem(7, x)"),
        Ok((
            "",
            ParseNode::Rem(
                Box::new(ParseNode::Int("7")),
                Box::new(ParseNode::Ident("x".into()))
            )
        ))
    );
}

#[test]
fn parenthesis() {
    assert_eq!(parser("(3)"), Ok(("", ParseNode::Int("3"))));
    assert_eq!(
        parser("(-3)"),
        Ok((
            "",
            ParseNode::Unary {
                op: "-",
                operand: Box::new(ParseNode::Int("3")),
            }
        ))
    );

    assert_eq!(
        parser("-(3)"),
        Ok((
            "",
            ParseNode::Unary {
                op: "-",
                operand: Box::new(ParseNode::Int("3")),
            }
        ))
    );
    assert_eq!(
        parser("-((4 - 3) + 2)"),
        Ok((
            "",
            ParseNode::Unary {
                op: "-",
                operand: Box::new(ParseNode::Binary {
                    op: "+",
                    lhs: Box::new(ParseNode::Binary {
                        op: "-",
                        lhs: Box::new(ParseNode::Int("4")),
                        rhs: Box::new(ParseNode::Int("3")),
                    }),
                    rhs: Box::new(ParseNode::Int("2")),
                }),
            }
        ))
    );
    assert_eq!(
        parser("3 + (2 + 3)"),
        Ok((
            "",
            ParseNode::Binary {
                op: "+",
                lhs: Box::new(ParseNode::Int("3")),
                rhs: Box::new(ParseNode::Binary {
                    op: "+",
                    lhs: Box::new(ParseNode::Int("2")),
                    rhs: Box::new(ParseNode::Int("3")),
                }),
            }
        ))
    );
}

#[test]
fn op_precedence() {
    assert_eq!(
        parser("2 - 3 * 2"),
        Ok((
            "",
            ParseNode::Binary {
                op: "-",
                lhs: Box::new(ParseNode::Int("2")),
                rhs: Box::new(ParseNode::Binary {
                    op: "*",
                    lhs: Box::new(ParseNode::Int("3")),
                    rhs: Box::new(ParseNode::Int("2")),
                }),
            }
        ))
    );
}

#[test]
fn basic() {
    assert_eq!(
        parser("-3"),
        Ok((
            "",
            ParseNode::Unary {
                op: "-",
                operand: Box::new(ParseNode::Int("3")),
            }
        ))
    );

    assert_eq!(
        parser("4-3"),
        Ok((
            "",
            ParseNode::Binary {
                op: "-",
                lhs: Box::new(ParseNode::Int("4")),
                rhs: Box::new(ParseNode::Int("3")),
            }
        ))
    );
    assert_eq!(
        parser("4 - 3"),
        Ok((
            "",
            ParseNode::Binary {
                op: "-",
                lhs: Box::new(ParseNode::Int("4")),
                rhs: Box::new(ParseNode::Int("3")),
            }
        ))
    );
    assert_eq!(
        parser("4 - 3 * 4"),
        Ok((
            "",
            ParseNode::Binary {
                op: "-",
                lhs: Box::new(ParseNode::Int("4")),
                rhs: Box::new(ParseNode::Binary {
                    op: "*",
                    lhs: Box::new(ParseNode::Int("3")),
                    rhs: Box::new(ParseNode::Int("4")),
                }),
            }
        ))
    );
    assert_eq!(
        parser("(4 - 3) * 4  "),
        Ok((
            "  ",
            ParseNode::Binary {
                op: "*",
                lhs: Box::new(ParseNode::Binary {
                    op: "-",
                    lhs: Box::new(ParseNode::Int("4")),
                    rhs: Box::new(ParseNode::Int("3")),
                }),
                rhs: Box::new(ParseNode::Int("4")),
            }
        ))
    );

    assert_eq!(
        parser("4==3"),
        Ok((
            "",
            ParseNode::Binary {
                op: "==",
                lhs: Box::new(ParseNode::Int("4")),
                rhs: Box::new(ParseNode::Int("3")),
            }
        ))
    );
}

#[test]
fn piecewise() {
    assert_eq!(
        parser("{-1 if x < 0; 1 if x > 0; otherwise 0}"),
        Ok((
            "",
            ParseNode::Piecewise {
                arms: vec![
                    (
                        Box::new(ParseNode::Unary {
                            op: "-",
                            operand: Box::new(ParseNode::Int("1")),
                        }),
                        Box::new(ParseNode::Binary {
                            op: "<",
                            lhs: Box::new(ParseNode::Ident("x".into())),
                            rhs: Box::new(ParseNode::Int("0")),
                        }),
                    ),
                    (
                        Box::new(ParseNode::Int("1")),
                        Box::new(ParseNode::Binary {
                            op: ">",
                            lhs: Box::new(ParseNode::Ident("x".into())),
                            rhs: Box::new(ParseNode::Int("0")),
                        }),
                    ),
                ],
                otherwise: Box::new(ParseNode::Int("0")),
            }
        ))
    );
}
