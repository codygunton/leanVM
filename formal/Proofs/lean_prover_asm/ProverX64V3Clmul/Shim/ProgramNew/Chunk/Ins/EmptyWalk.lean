module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The empty map's insert: the walks

From `K` with the root `0`: `malloc(368)`, which returns to `M0`; from `M0` to `handle_alloc_error`
(`stopAt`) when it failed, else to `MB`, the block a region; from `MB`, the new root written (its
`parent` `0`, its length `1`, the key and an empty `Vec<u16>`), to the key's entry `PG`. The edges'
checks, decided here (rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk weK := run code jt cuts K.i K.S

sym_walk weM0 := run code jt cuts M0.i M0.S

sym_walk weMB := run code jt cuts MB.i MB.S

sym_walk weStop := run code jt [] stopAt stopS

/-- `K → M0`: the word counter's slot (ECX, 4 bytes). -/
def σeKM : List (Nat × Sym) := [(75, .un .trunc .W32 (.var 76))]

/-- `MB → PG`: the root, its height `0`, the length one more, the entry (node `80`, index `79`,
its `Vec` at `85`). -/
def σeBG : List (Nat × Sym) :=
  [(69, .ptr 11 0), (70, .lit 0), (71, .bin .add .W64 (.var 71) (.lit 1)), (73, .ptr 11 0),
    (79, .lit 0), (80, .ptr 11 0), (85, .ptr 11 96)]

/-- The new root's writes, and the frame's. -/
def limeBG : List (Nat × Nat × Nat) := [(0, 0, fsz), (11, 0, 368)]

theorem ok_eKM : callOk2 σeKM [(.rax, 81)] [] K M0 11 weK.S0 [(0, 0, fsz)] [] [] = true := by
  decide +kernel
theorem ok_eM0B : edgeOk2 [] M0 MB 11 weM0.S0 [] = true := by decide +kernel
theorem ok_eBG : edgeOk2 σeBG MB PG 11 weMB.S0 limeBG = true := by decide +kernel

theorem ww_eK0 : writesWithin weK.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_eM0 : writesWithin weM0.S0 [] = true := by decide +kernel
theorem ww_eB : writesWithin weMB.S0 limeBG = true := by decide +kernel

/-- `malloc` takes `368` in RDI, RSP the frame's base. -/
theorem rdi_eK : weK.S0.reg .rdi = some (.lit 368) := by decide +kernel
theorem rsp_eK : weK.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
/-- At `handle_alloc_error`'s call site, RSP 8 into the frame. -/
theorem rsp_eStop : weM0.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- The new root: `parent` `0` at `0`, the key at `8`, the `Vec` (capacity `0`, buffer `2`,
length `0`) at `96`, the length `1` at `362`. -/
theorem weB_par : ∀ t < 8, findWrite 11 (0 + t) weMB.S0.mem = some (.lit 0, t) := by decide +kernel
theorem weB_key : ∀ t < 8, findWrite 11 (8 + t) weMB.S0.mem = some (.var 78, t) := by decide +kernel
theorem weB_cap : ∀ t < 8, findWrite 11 (96 + t) weMB.S0.mem = some (.lit 0, t) := by decide +kernel
theorem weB_ptr : ∀ t < 8, findWrite 11 (104 + t) weMB.S0.mem = some (.lit 2, t) := by decide +kernel
theorem weB_vlen : ∀ t < 8, findWrite 11 (112 + t) weMB.S0.mem = some (.lit 0, t) := by
  decide +kernel
theorem weB_len : ∀ t < 2, findWrite 11 (362 + t) weMB.S0.mem = some (.lit 1, t) := by decide +kernel

/-- The dirty ranges are covered. -/
theorem cov_eKM : (K.dirty ++ [(0, 0, fsz)]).all (covered σeKM [81] K M0) = true := by decide +kernel
theorem cov_eM0B : M0.dirty.all (covered [] [] M0 MB) = true := by decide +kernel
theorem cov_eBG : MB.dirty.all (covered σeBG [] MB PG) = true := by decide +kernel
theorem cov_eBG0 : ([(0, 0, fsz)] : List (Nat × Nat × Nat)).all (covered σeBG [] MB PG) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
