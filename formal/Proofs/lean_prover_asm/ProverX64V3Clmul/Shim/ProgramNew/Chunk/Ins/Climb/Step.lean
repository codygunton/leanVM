module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepXL
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepNFEnd
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkF
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkNF

/-!
# A level of the climb

`climb_step`: from `Cl` (a node split at height `h`, its middle entry and right half for its parent
`P`), knowing `P`'s length `n` and the left node's index `pi` in it (`cl_clk`):

- `n < 11`: the middle entry and the right half go into `P` (`nf_kl`), to the key's entry (`kl_pg`);
- `n = 11`: `P` is split (`clk_fm` to `xl_end`): `malloc(464)` for its new node `N` (or
  `handle_alloc_error`), the copies, `N`'s children reparented, the insert into the half, then the
  climb one level up or a new root.

The panics of a level: `_330` is dead in every walk (`c330_dead`); `_331`, `_332` and `_335` have no
leaf in the walks (`okF`); the no-split sentinel at `.LBB188_224` is dead (`c97_dead`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **A level of the climb.** -/
theorem climb_step (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S) (hmv : MemmoveSpec rt Sc)
    (hcp : MemcpySpec rt Sc) (hmal : MallocSpec rt Sc) : ClimbStep rt S := by
  intro r hr cj w h H g st hA
  obtain ⟨pi, n, hpin, hn11, hK⟩ := cl_clk hA
  rcases Nat.lt_or_ge n 11 with hn | hn
  · -- a non-full parent
    have hok := okNF_all n hn pi (by omega)
    refine Eventually.bind (nf_kl hr hS hSc hmv hn hok (at_facts hK (pk_qi hn hK.p)))
      fun st1 ⟨g1, hA1⟩ => ?_
    exact (kl_pg hr hS hn hpin hok hA1).mono fun _ h => .inl (.inr h)
  · -- a full parent
    obtain rfl : n = 11 := by omega
    have hpi : pi < 12 := by omega
    have hok := okF_all pi hpi
    refine Eventually.bind (clk_fm hr hS hSc hmal hok hK) fun st1 ⟨g1, hA1⟩ => ?_
    refine Eventually.bind (fm_fb hr hS hok hA1) fun st2 h2 => ?_
    rcases h2 with h2 | ⟨g2, hA2⟩
    · exact .done _ (.inl (.inl h2))
    have h96 := hA2.p.1
    refine Eventually.bind (fb_f3 hr hS hSc hcp hok hA2) fun st3 ⟨g3, hA3⟩ => ?_
    refine Eventually.bind (f3_fl hr hS hok h96 hA3) fun st4 ⟨g4, hA4⟩ => ?_
    refine Eventually.bind (fl_fx hr hS hpi hok h96 hA4)
      fun st5 ⟨c97, c98, c99, c100, hmv5, g5, hA5⟩ => ?_
    refine Eventually.bind (fx_xl hr hS hSc hmv hpi hok hA5) fun st6 ⟨g6, hA6⟩ => ?_
    exact (xl_end hr hS hpi hok hmv5 hA6).mono fun _ h =>
      h.elim (fun h => .inr (.inr h)) fun h => .inr (.inl h)

end

end

#guard_axioms climb_step

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
