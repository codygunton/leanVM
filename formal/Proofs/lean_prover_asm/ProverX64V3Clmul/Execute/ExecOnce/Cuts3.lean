module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts2

/-!
# `execute_once` (x86-64): the cut at `Plan::new`'s dispatch's head (244)

From `p231` (231) the code stores the job's captures and calls `__tls_get_addr` (243) for `IN_TASK`'s
block; its return (244) is the dispatch kit's head (`ExecOnce.Disp`, `eoK.head`). The cut `tlsC`
there (each word in `ExecOnce`'s region `0`, RSP `- 8`, so the code's `o(%rsp)` is `o + 8`):

- RAX `__tls_get_addr`'s result (ghost 51), RBX the chunks (ghost 49), RBP `k` (ghost 43), R13 `n`,
  R14 the no-chunk flag (ghost 50), R15 `t` (ghost 45);
- the job's captures: the chunks' buffer at `88` (`80(%rsp)`, the output's slots), the captures'
  pair at `216` (`(&80(%rsp), &464(%rsp))`: the slots' address's address and the events' `Vec`'s
  address's address), the job's environment at `600` (`592(%rsp)`, `&208(%rsp)`), `&events` at
  `472`; the chunks' `Vec` at `1496` (its count, buffer and length `0`), which the code reads after
  the dispatch.

`Plan::new`'s closure's environment (`PlanEnv`) is then: `env` region `0`'s `600`, `cap` its `216`,
`outp` its `88`, `slots` ghost 48, `lp` its `472`, `vec` its `152`, `lists` ghost 34, `n` ghost 45.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The words at `tlsC`: `p231`'s and the job's captures. -/
def tlsWords : List Write :=
  idxWords ++ [⟨0, 48, 8, nS⟩, ⟨0, 88, 8, .var 48⟩, ⟨0, 152, 8, .var 35⟩, ⟨0, 160, 8, .var 34⟩,
    ⟨0, 168, 8, .var 45⟩, ⟨0, 216, 8, .ptr 0 88⟩, ⟨0, 224, 8, .ptr 0 472⟩, ⟨0, 472, 8, .ptr 0 152⟩,
    ⟨0, 600, 8, .ptr 0 216⟩, ⟨0, 768, 8, n4S⟩, ⟨0, 776, 8, .var 36⟩, ⟨0, 1496, 8, .var 49⟩,
    ⟨0, 1504, 8, .var 48⟩, ⟨0, 1512, 8, .lit 0⟩]

/-- **`__tls_get_addr`'s return** (244, the dispatch's head): its result (ghost 51). -/
def tlsC : Cut2 where
  i := 244
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rax, .var 51), (.rbx, .var 49), (.rbp, .var 43), (.r13, nS),
    (.r14, .var 50), (.r15, .var 45)]
  words := tlsWords
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The cuts of P1 up to the dispatch's head. -/
def cuts3 : List Nat := cuts2 ++ [244]

end

end ProverX64V3Clmul.Execute.ExecOnce
