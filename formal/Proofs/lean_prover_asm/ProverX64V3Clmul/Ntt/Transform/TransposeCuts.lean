module

public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# `AdditiveNttF64::transform`: the cuts of the transpose's setup

`c196r` is `c196` with R8 named: at 182 the code loads the window's length into R8, and 208 compares the transpose's
slice with it. `c290` is the transpose's call of `__tls_get_addr@PLT`, before it runs, with the job in the frame.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **`.L…_36`** (directive `196`) with R8: `c196`, and R8 the window's length (ghost `39`, the word at `8` of the
window's header, loaded at 182). -/
def c196r : Cut2 :=
  base 196 [(.rax, .var 28), (.rbx, .bin .sub .W64 (.var 21) (.var 2)), (.rbp, .var 25), (.r8, .var 39),
    (.r12, .var 2), (.r14, .lit 3)] (logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW)

/-- The transpose's closure in the frame (`transpose_lane_major`'s job, 196 to 289), region `0`'s offsets. The job's
environment at `176` (`168(%rsp)`) is the closure at `88`, whose two words are the captures' word (`296`) and the
output's view (`216`). The captures at `328` are the addresses of `tile_rows` (`152`), `row_words` (`200`) and `pad`
(`128`), the message's address and length, and the addresses of `rows` (`208`) and `stream` (`192`). The values are
`pad` (ghost `62`), `tile_rows` (`63`), `stream` (`64`, one byte), `rows` (`65`), the view's output (`66`), chunk (`67`)
and length (`68`), the message's address (`69`) and length (`78`), and `row_words` (`79`). -/
def tlmWords : List Write :=
  [⟨0, 88, 8, .ptr 0 296⟩, ⟨0, 96, 8, .ptr 0 216⟩, ⟨0, 176, 8, .ptr 0 88⟩, ⟨0, 296, 8, .ptr 0 328⟩,
    ⟨0, 328, 8, .ptr 0 152⟩, ⟨0, 336, 8, .ptr 0 200⟩, ⟨0, 344, 8, .ptr 0 128⟩, ⟨0, 352, 8, .var 69⟩,
    ⟨0, 360, 8, .var 78⟩, ⟨0, 368, 8, .ptr 0 208⟩, ⟨0, 376, 8, .ptr 0 192⟩,
    ⟨0, 128, 8, .var 62⟩, ⟨0, 152, 8, .var 63⟩, ⟨0, 192, 1, .var 64⟩, ⟨0, 200, 8, .var 79⟩,
    ⟨0, 208, 8, .var 65⟩, ⟨0, 216, 8, .var 66⟩, ⟨0, 224, 8, .var 67⟩, ⟨0, 232, 8, .var 68⟩]

/-- **The transpose's call of `__tls_get_addr@PLT`** (directive `290`), before it runs: RDI the address of `IN_TASK`'s
`tls_index`, R14 the task count (ghost `31`), the closure in the frame (`tlmWords`). -/
def c290 : Cut2 :=
  base 290 [(.rdi, .label ProverAsm.Runtime.inTaskTlsIndexLabel), (.rbp, .var 25), (.r12, .var 2), (.r14, .var 31)]
    (logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++ tlmWords)

end

end ProverX64V3Clmul.Ntt.Transform
