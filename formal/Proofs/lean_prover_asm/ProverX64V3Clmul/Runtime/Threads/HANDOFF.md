# Threads, step 1c: where it stands (handoff)

Branch `prover-fv/worker/a/a-threads`. Design page: `docs/ai/prover-fv/drafts/live/THREADS.md` (outside the repository); review: `THREADS-review.md` there.

Done in this folder: `Design/` (the run relation, `arch`, `Disciplined`, `DrainEnds`, checks), `ReadFrame.lean` (1a, `step1Acc_agree`), `Lift.lean` (1b: `StepAt`, `stepAt_of_acc`, `stepAt_any`, `can_step`, `run_lift`), `Drain/Walks.lean` (1c's walks: `headT` 0, `loadT` 21, `firstT` 40, `claimT` 49, `backT1` 58, `nextT` 77, `claim2T` 85, `backT2` 94 with the `Pool` region from offset 136 and RBX, RDI at `.ptr 1 (-136)`; `ctr20`, `ctr48`, `ctr57`, `ctr84`, `ctr93` with the whole `Pool`). Their leaves are in the module's header.

Left for 1c, in order:

1. `Drain/Steps.lean`: the run lemmas of `ProverAsm/Runtime/X64/Drain/Steps.lean` (`head_run`, `back_run`, `first_run`, `next_run`, `leave_run`) again, by `walk_thenAcc` (`Elf/X64/Sym/WalkAcc.lean`) instead of `walk_then`, in `Eventually (Sym.step1Acc Rd Wr Host.exe)`; the environment's region 1 is `(reg x .rdi + 136, 504)`; `At` and `Calls` without `ctr`; divisions by `step_divAcc` (`Elf/X64/Sym/Div.lean`; the old `div_run` is `step1`). `hop1_eq`, `hop2_eq` of the old `Walks.lean` serve (they read no memory). Each lemma ends at a counter access.
2. One lemma per counter access, in `StepAt lib K` form by `stepAt_any`, from any memory `d`: the loads at 20 (into RDX), 57 and 93 (into RAX) give `wordOf d (p + 128) 8`; the `lock xadd` at 48 and 84 gives RSI the old word and adds the batch. Use the `ctr*` walks with `Env.ofMachine` of the state with memory `d`.
3. The composition: `K` = the frame (88 bytes below the entry's RSP plus the return address), `Pool[136, 640)`, `TOPOLOGY`'s 20 bytes, the vtable's slot; each segment by `stepAt_of_acc` (its regions are inside `K`), joined with the counter steps by `eventually_trans`; the loop by induction on the tasks left (`job.tasks - v` falls at each `lock xadd` that claims a range); the claims as premises in `StepAt` form, for every `[Host]` (P.08's masked host). Then `run_lift` with the other threads keeping `K`.

Watch: `Ag K K` is agreement on `K`; `StepAt`'s step is `step1Acc ⊤ ⊤` (the footprint is spent by `stepAt_of_acc`). `run_lift` needs `lib (label! "syscall")` and `Spawn` only at library places.
