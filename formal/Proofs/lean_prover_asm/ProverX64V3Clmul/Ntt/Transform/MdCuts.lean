module

public import ProverX64V3Clmul.Ntt.Transform.TpAfter

/-!
# `transform`: the cuts from the end of the gathered passes (820) to the deep pass's dispatch (1021)

The cuts are `mdBase`: `gaRs`' regions (`base`'s and the dispatcher's `IN_TASK` byte, `0` here), the plan's words, and
the stack argument's alias. The walks write the frame and the source's record (`dirtyM`).

| cut | directive | place |
| --- | --- | --- |
| `c820r` | 820 | after a gathered pass: the source is `Replicas`, its tag `0` |
| `c841` | 841 | after the call of `replicate` |
| `c842` | 842 | the source is `Replicas` in R14, on both ways |
| `c1160m` | 1160 | no layer is left for a deep pass |
| `c892` | 892 | the deep pass's setup, `par_log` known |
| `c1021` | 1021 | the deep pass's call of `__tls_get_addr@PLT`, before it runs, the job's words in the frame |

After a transpose the walk starts at `c820c`: `c820t` (`TpAfter.lean`), the source's tag `1`, with the return address
of the call of `replicate`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Where the walks from 820 write: the frame, the source's record, and the `IN_TASK` byte before them. -/
def dirtyM : List (Nat × Nat × Nat) := [(0, 0, 624), (3, 0, 32), (7, 0, 1)]

/-- The words of every cut from 820 on: `TOPOLOGY`'s `Once` word, the saved registers, the plan's words, the `IN_TASK`
byte `0`. -/
def mdW : List Write :=
  [⟨5, 16, 4, .lit 0⟩] ++ savedW ++ argW ++ logW ++ storedW ++ [⟨0, 32, 8, .var 21⟩, ⟨0, 64, 8, .var 26⟩] ++ gW ++
    [⟨7, 0, 1, .lit 0⟩]

/-- The fields of a cut from 820 on. -/
def mdBase (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := gaRs
  regs := (.rsp, .ptr 0 8) :: regs
  words := mdW ++ words
  dirty := dirtyM
  born := [7]
  labels := entry.labels
  ro := [1, 2, 5, 6]
  aliases := stkA

/-- **After a gathered pass** (`.L…_137`, directive `820`): RBP `log_d`, R12 `start`, R14 the source's tag `0`. -/
def c820r : Cut2 := mdBase 820 [(.rbp, .var 21), (.r12, .var 2), (.r14, .lit 0)] []

/-- **After a transpose** with no gathered pass (`c820t`), for the walk to the call of `replicate`. -/
def c820c : Cut2 := { c820t with ret := 841 }

/-- **After the call of `replicate`** (directive `841`). -/
def c841 : Cut2 := mdBase 841 [(.rbx, .lit 0), (.rbp, .var 21), (.r12, .var 2)] []

/-- **The source is `Replicas`** (`.L…_142`, directive `842`): RBX the source's word at `8` (ghost `100`). -/
def c842 : Cut2 := mdBase 842 [(.rbx, .var 100), (.rbp, .var 21), (.r14, .lit 0)] []

/-- `c842` with ZMM0 as it is: the walk stores its low two words into the source's record. -/
def c842v : Cut2 := { c842 with vregs := [(.mm0, (List.range 8).map (.vreg .mm0))] }

/-- The source's record as the code leaves it: the tag `0`, the word at `8`. -/
def srcW : List Write := [⟨3, 0, 8, .lit 0⟩, ⟨3, 8, 8, .var 100⟩]

/-- **No deep pass** (`.L…_190`, directive `1160`): RDX `deep_start`, RBP's low byte the defer flag
(ghost `84`), R13 the sink's vtable (ghost `87`), RBP's low byte the defer flag (ghost `84`). -/
def c1160m : Cut2 := mdBase 1160 [(.rdx, .var 26), (.rbp, .var 84), (.r13, .var 87)] srcW

/-- The registers from 892 to 1021: RBP's low byte the defer flag (ghost `84`), R12 `log_d - deep_start` (`85`), R13 the
sink's vtable (`87`), R15 the deep pass's sink (`83`). -/
def regsM : List (Reg64 × Sym) := [(.rbp, .var 84), (.r12, .var 85), (.r13, .var 87), (.r15, .var 83)]

/-- **The deep pass's setup** (`.L…_148`, directive `892`): RCX `par_log` (ghost `86`), R8 `log_d`. -/
def c892 : Cut2 :=
  mdBase 892 ([(.rcx, .var 86), (.r8, .var 21), (.rbx, .var 100), (.r14, .lit 0)] ++ regsM) srcW

/-- The plan's copy at `320(%rsp)`: `log_d`, `num_ntts`, `start`, `deep_start`, `max_g`, `log_task` (ghost `89`), a
task's words (`90`), `outer` (`91`), the sink's two words, the defer byte (`95`). -/
def deepPlanW : List Write :=
  [⟨0, 328, 8, .var 21⟩, ⟨0, 336, 8, .var 29⟩, ⟨0, 344, 8, .var 2⟩, ⟨0, 352, 8, .var 26⟩, ⟨0, 360, 8, .var 27⟩,
    ⟨0, 368, 8, .var 89⟩, ⟨0, 376, 8, .var 90⟩, ⟨0, 384, 8, .var 91⟩, ⟨0, 392, 8, .var 83⟩, ⟨0, 400, 8, .var 87⟩,
    ⟨0, 408, 1, .var 95⟩]

/-- The values that the closure captures: `log_d`, `num_ntts`, `deep_start`, a task's words, `outer`, `log_task`, the
sink's two words, the window's first task (ghost `92`). -/
def deepValW : List Write :=
  [⟨0, 544, 8, .var 21⟩, ⟨0, 552, 8, .var 29⟩, ⟨0, 560, 8, .var 26⟩, ⟨0, 568, 8, .var 90⟩, ⟨0, 192, 8, .var 91⟩,
    ⟨0, 200, 8, .var 89⟩, ⟨0, 296, 8, .var 83⟩, ⟨0, 304, 8, .var 87⟩, ⟨0, 208, 8, .var 92⟩]

/-- The closure's ten captures at `208(%rsp)`, addresses. -/
def deepCapW : List Write :=
  [⟨0, 216, 8, .ptr 0 208⟩, ⟨0, 224, 8, .ptr 0 328⟩, ⟨0, 232, 8, .ptr 0 568⟩, ⟨0, 240, 8, .ptr 2 0⟩,
    ⟨0, 248, 8, .ptr 0 544⟩, ⟨0, 256, 8, .ptr 0 552⟩, ⟨0, 264, 8, .ptr 0 560⟩, ⟨0, 272, 8, .ptr 0 192⟩,
    ⟨0, 280, 8, .ptr 0 296⟩, ⟨0, 288, 8, .ptr 0 200⟩]

/-- The job's environment: the word at `120(%rsp)`, the two words at `168(%rsp)`, the captures' address at `144(%rsp)`,
the view at `32(%rsp)` (the window's words, ghost `93`, a task's words, their count, ghost `94`). -/
def deepEnvW : List Write :=
  [⟨0, 128, 8, .ptr 0 176⟩, ⟨0, 176, 8, .ptr 0 152⟩, ⟨0, 184, 8, .ptr 0 40⟩, ⟨0, 152, 8, .ptr 0 216⟩,
    ⟨0, 40, 8, .var 93⟩, ⟨0, 48, 8, .var 90⟩, ⟨0, 56, 8, .var 94⟩]

/-- The deep pass's words. -/
def deepW : List Write := deepPlanW ++ deepValW ++ deepCapW ++ deepEnvW

/-- **The deep pass's call of `__tls_get_addr@PLT`** (directive `1021`), before it runs: R14 the task count (ghost
`88`). -/
def c1021 : Cut2 :=
  { mdBase 1021 ([(.rdi, .label ProverAsm.Runtime.inTaskTlsIndexLabel), (.r14, .var 88)] ++ regsM) (srcW ++ deepW) with
    ret := 1022 }

end

end ProverX64V3Clmul.Ntt.Transform
