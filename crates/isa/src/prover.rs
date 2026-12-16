//! What the crates both provers share (`aggregation`, `lean_vm`) need of a prover. Each prover tree implements
//! [`Prover`] once, beside its `cpu::prove`.

use crate::Program;
use verifier::{E, layout::N_TABLES};

/// A prover of ISA programs, and the thread pool and field kernels it brings for the work around a proof.
pub trait Prover: 'static {
    /// The prover's name: `stable` or `experimental`.
    const NAME: &'static str;

    /// Warm up the prover's thread pool, so that no timed work pays for starting it. Idempotent.
    fn init();

    /// Fixes the thread pool's size before it starts; `0` keeps the default. Panics if it is already another.
    fn set_num_threads(n: usize);

    /// Sets whether proofs trade proving time for lower peak memory. A prover without the trade ignores it.
    fn set_low_memory(_on: bool) {}

    /// Prove an execution of `program` on `public_input` at the code rate `2^-log_inv_rate`, or say why there is none.
    /// `witness` names the streams of its `hint_witness` calls, each with one entry per call, in the order they are
    /// popped, and no two with one name.
    fn prove(
        program: &Program,
        witness: &[(String, Vec<Vec<E>>)],
        public_input: [E; 2],
        log_inv_rate: usize,
    ) -> Result<(Vec<u8>, Stats), String>;

    /// [`Self::prove`] with the public input and some of the streams given late: `late` returns them, and is called
    /// once, when the run first pops a stream `witness` lacks, so the caller can compute them meanwhile. The proof is
    /// the one [`Self::prove`] makes with all of it from the start. A run that wrote the public input's cells before
    /// then fails without calling `late`; a hint that read them read zero, which the run cannot detect. Proving fails
    /// if `late` returns `None` or a stream `witness` has, and, where `late` is called mid-run, if the run never
    /// needs it. This default calls `late` before the run.
    fn prove_late(
        program: &Program,
        mut witness: Vec<(String, Vec<Vec<E>>)>,
        late: impl FnOnce() -> Option<Late>,
        log_inv_rate: usize,
    ) -> Result<(Vec<u8>, Stats), String> {
        let (streams, public_input) = late().ok_or("no late advice")?;
        witness.extend(streams);
        Self::prove(program, &witness, public_input, log_inv_rate)
    }

    /// `f(i)` for every `i < n`, on the thread pool. `f` must not dispatch to the pool itself.
    fn map_collect<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T>;

    // The deferred claims' batching (`aggregation`): its two passes over the stacked bytecode, in the prover's
    // fastest form.

    /// `Σ_r weights[r] · rows[r]`, over the `weights.len()` rows of `K` words that `rows` holds end to end. A prover
    /// may require the row count and the row width to be multiples of 8.
    fn combine_rows(rows: &[u64], weights: &[E]) -> Vec<E>;

    /// Each row's dot product with `weights`, over the rows of `weights.len()` `K` words that `rows` holds end to end.
    /// A prover may require the row width to be a multiple of 8.
    fn dot_rows(rows: &[u64], weights: &[E]) -> Vec<E>;
}

/// What [`Prover::prove_late`] gets late: witness streams, and the public input.
pub type Late = (Vec<(String, Vec<Vec<E>>)>, [E; 2]);

/// Run statistics returned with a proof.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Executed instructions.
    pub cycles: usize,
    /// Rows per table the program executed, in the order of [`Self::TABLES`].
    pub table_heights: [usize; N_TABLES],
    /// Committed words: the columns' lengths, before the stack's pad to a power of two.
    pub total_committed: usize,
    /// Cells actually touched, before the pad to a power of two.
    pub memory_used: usize,
}

impl Stats {
    /// Table names in `table_heights` order.
    pub const TABLES: [&'static str; N_TABLES] = ["XOR", "MUL", "SET", "DEREF", "JUMP", "KECCAK"];
}
