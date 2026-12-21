//! minicas for the web: minicas compiled to one WebAssembly module, with a
//! JavaScript wrapper in `js/minicas.js` and a demo page in `demo/`.
//!
//! The module has three functions. Each returns a report as JSON:
//!
//! - [`describe()`] parses an expression and returns its type, its
//!   variables, its tree, its simplified, factorised and expanded forms,
//!   the result of constant folding and, for a constant expression, its values.
//! - [`evaluate()`] evaluates an expression with values or intervals for
//!   its variables.
//! - [`rearrange()`] rearranges an equation to make a variable its
//!   subject.
//!
//! # The module's interface
//!
//! The module does not use `wasm-bindgen` and imports nothing from the
//! host. It exports five functions and its memory. Strings are passed as
//! UTF-8 bytes in that memory. `js/minicas.js` wraps these functions, so
//! this section is only for callers that do not use the wrapper.
//!
//! - `mc_alloc(len) -> ptr`: allocates `len` bytes for the caller to fill.
//! - `mc_free(ptr, len)`: frees `len` bytes at `ptr`. The memory must come
//!   from `mc_alloc`, or be the result of another function.
//! - `mc_describe(ptr, len) -> ptr`: reads `len` bytes of an expression at
//!   `ptr` and returns the report of [`describe()`]. The result is the
//!   length of the report in bytes as a 4-byte little-endian integer,
//!   followed by that many bytes of JSON. The caller must free all
//!   `4 + length` bytes of the result, and its own input.
//! - `mc_evaluate(expr_ptr, expr_len, ptr, len) -> ptr`: the same as
//!   `mc_describe`, for an expression and the values of its variables.
//!   Returns the report of [`evaluate()`]. The caller frees both inputs.
//! - `mc_rearrange(equation_ptr, equation_len, ptr, len) -> ptr`: the same
//!   as `mc_describe`, for an equation and the name of a variable. Returns
//!   the report of [`rearrange()`]. The caller frees both inputs.
//!
//! To build the module, run `crates/wasm/build.sh`. The script puts the
//! module in the same directory as the JavaScript.

mod describe;
mod evaluate;
mod json;
mod rearrange;
mod value;

pub use describe::describe;
pub use evaluate::evaluate;
pub use json::Json;
pub use rearrange::rearrange;

/// The size in bytes of the length prefix of a result.
const HEADER: usize = size_of::<u32>();

/// Allocates `len` zeroed bytes in the module's memory. Free them with
/// [`mc_free`].
#[unsafe(no_mangle)]
pub extern "C" fn mc_alloc(len: usize) -> *mut u8 {
    leak(vec![0; len])
}

/// Frees `len` bytes at `ptr`.
///
/// # Safety
///
/// `ptr` must be a pointer that [`mc_alloc`] returned for a request of
/// `len` bytes, or a result that another function of this module
/// returned, with `len` equal to the full size of the result. The memory
/// must not already be freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_free(ptr: *mut u8, len: usize) {
    // SAFETY: the caller guarantees that this is a boxed slice of `len` bytes
    // that `leak` released, and that it is not freed yet.
    drop(unsafe { Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, len)) });
}

/// Calls [`describe()`] on the expression in the `len` bytes at `ptr`. The
/// result is the length of the report in bytes as a little-endian `u32`,
/// followed by that many bytes of JSON. Free the result with [`mc_free`].
///
/// Bytes that are not valid UTF-8 are replaced with U+FFFD, which is not
/// valid in an expression.
///
/// # Safety
///
/// `ptr` must point to `len` bytes that can be read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_describe(ptr: *const u8, len: usize) -> *mut u8 {
    // SAFETY: the caller guarantees `len` readable bytes at `ptr`.
    let input = unsafe { text(ptr, len) };
    leak(result(&describe(&input)))
}

/// Calls [`evaluate()`] with the expression in the `expr_len` bytes at
/// `expr_ptr` and the values of the variables in the `len` bytes at `ptr`.
/// The result has the same layout as the result of [`mc_describe`]. Free
/// the result with [`mc_free`].
///
/// # Safety
///
/// `expr_ptr` must point to `expr_len` bytes that can be read, and `ptr`
/// must point to `len` bytes that can be read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_evaluate(
    expr_ptr: *const u8,
    expr_len: usize,
    ptr: *const u8,
    len: usize,
) -> *mut u8 {
    // SAFETY: the caller guarantees `expr_len` readable bytes at `expr_ptr`
    // and `len` readable bytes at `ptr`.
    let (expr, assignments) = unsafe { (text(expr_ptr, expr_len), text(ptr, len)) };
    leak(result(&evaluate(&expr, &assignments)))
}

/// Calls [`rearrange()`] with the equation in the `equation_len` bytes at
/// `equation_ptr` and the name of the variable in the `len` bytes at
/// `ptr`. The result has the same layout as the result of
/// [`mc_describe`]. Free the result with [`mc_free`].
///
/// # Safety
///
/// `equation_ptr` must point to `equation_len` bytes that can be read, and
/// `ptr` must point to `len` bytes that can be read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn mc_rearrange(
    equation_ptr: *const u8,
    equation_len: usize,
    ptr: *const u8,
    len: usize,
) -> *mut u8 {
    // SAFETY: the caller guarantees `equation_len` readable bytes at
    // `equation_ptr` and `len` readable bytes at `ptr`.
    let (equation, target) = unsafe { (text(equation_ptr, equation_len), text(ptr, len)) };
    leak(result(&rearrange(&equation, &target)))
}

/// Reads `len` bytes at `ptr` as UTF-8 text. Bytes that are not valid
/// UTF-8 become U+FFFD.
///
/// # Safety
///
/// `ptr` must point to `len` bytes that can be read, for the lifetime of
/// the result.
unsafe fn text<'a>(ptr: *const u8, len: usize) -> std::borrow::Cow<'a, str> {
    // SAFETY: the caller guarantees `len` readable bytes at `ptr`.
    String::from_utf8_lossy(unsafe { std::slice::from_raw_parts(ptr, len) })
}

/// Returns the report as the length of its JSON text in bytes, as a
/// little-endian `u32`, followed by the JSON text.
fn result(report: &Json) -> Vec<u8> {
    let json = report.to_string();
    let len = u32::try_from(json.len()).expect("a report is smaller than 4 GiB");
    let mut out = Vec::with_capacity(HEADER + json.len());
    out.extend(len.to_le_bytes());
    out.extend(json.bytes());
    out
}

/// Leaks `bytes` and returns a pointer to them. The caller owns the memory
/// until it calls [`mc_free`].
fn leak(bytes: Vec<u8>) -> *mut u8 {
    Box::into_raw(bytes.into_boxed_slice()).cast()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Copies the text into memory from [`mc_alloc`].
    fn alloc(text: &str) -> (*mut u8, usize) {
        let ptr = mc_alloc(text.len());
        // SAFETY: `mc_alloc` returned `text.len()` writable bytes.
        unsafe { std::ptr::copy_nonoverlapping(text.as_ptr(), ptr, text.len()) };
        (ptr, text.len())
    }

    /// Reads and frees a result.
    fn take(output: *mut u8) -> String {
        // SAFETY: `output` is a result of this module, with a length prefix
        // of `HEADER` bytes and that many bytes of JSON after it.
        unsafe {
            let len = u32::from_le_bytes(*output.cast::<[u8; HEADER]>()) as usize;
            let json = std::slice::from_raw_parts(output.add(HEADER), len);
            let json = String::from_utf8(json.to_vec()).expect("the report is UTF-8");
            mc_free(output, HEADER + len);
            json
        }
    }

    #[test]
    fn mc_describe_returns_the_length_then_the_json_bytes() {
        let (ptr, len) = alloc("x + x");
        // SAFETY: `ptr` holds `len` bytes, and is freed once.
        let report = take(unsafe { mc_describe(ptr, len) });
        unsafe { mc_free(ptr, len) };
        assert_eq!(report, describe("x + x").to_string());
    }

    #[test]
    fn mc_evaluate_reads_both_inputs() {
        let (e, e_len) = alloc("x * 2");
        let (a, a_len) = alloc("x = 21");
        // SAFETY: each pointer holds its length in bytes, and is freed once.
        let report = take(unsafe { mc_evaluate(e, e_len, a, a_len) });
        unsafe {
            mc_free(e, e_len);
            mc_free(a, a_len);
        }
        assert!(report.contains(r#""text":"42""#), "{report}");
    }

    #[test]
    fn mc_rearrange_reads_both_inputs() {
        let (e, e_len) = alloc("y = x + 1");
        let (t, t_len) = alloc("x");
        // SAFETY: each pointer holds its length in bytes, and is freed once.
        let report = take(unsafe { mc_rearrange(e, e_len, t, t_len) });
        unsafe {
            mc_free(e, e_len);
            mc_free(t, t_len);
        }
        assert!(report.contains(r#""subject":"x""#), "{report}");
    }
}
