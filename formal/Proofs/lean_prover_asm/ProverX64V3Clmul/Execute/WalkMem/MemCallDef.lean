module

public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.WalkMem.CalleesPart

/-!
# A call of `walk::<Mem>` on its `Mem` (x86-64)

`MemCallPre` and `MemCallPost` (in `CalleesPart`): a call on the `Mem` at `ma` steps the model's `Mem GPow`, held in
memory as `MemHeld`. The other labels of the callees are here.
`ErrArgs`: the arguments of a call that may report a conflict. `LinkPoolsOk`: the constants that `Mem::link` reads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (OutOk SitesAt errBytes WordE)

@[expose] public section

/-! ## Labels -/

/-- `Mem::spread`. -/
def memSpreadLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem6spread"

/-- `Mem::link`. -/
def memLinkLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem4link"

/-- `Mem::conflict`. -/
def memConflictLabel : Label :=
  "_RNvMs9_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7executeNtB5_3Mem8conflict"

/-- `RawVec<u32>::grow_one`, `lean_vm_core`'s copy: the links' `Vec<u32>`s and `spread`'s stack. -/
def u32GrowOneLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecmE8grow_oneCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-! ## What some calls take besides -/

/-- **The program's sites from the `Mem` at `ma`, framed by `R`**: its program pointer (at `728`)
to the sites `ExecError::new` reads (`SitesAt`), which hold in every memory agreeing with `d` on
`R`, their bytes (`sitesFoot`) there among `R`. -/
def ProgSitesAt (d : DataMem) (ma : BitVec 64) (R : BitVec 64 → Prop) : Prop :=
  ∃ p : BitVec 64, WordAt d (ma + 728#64) 8 p.toNat ∧
    ∀ d' : DataMem, (∀ q, R q → d'.get? q = d.get? q) →
      SitesAt d' p ∧ ∀ q, SegWalk.sitesFoot d' p q → R q

/-- **The arguments of a call that may report a conflict**: the result's 104 bytes at RDI (`OutOk`)
and the word's 24 bytes at RCX (`OutOk`'s conditions: data memory apart from the stack, none the
runtime's or a GOT slot), each apart from the `Mem`'s regions and from `TABLE` and its blocks (`Mem::spread`
reads the word again after `Mem::grow`, which may write `TABLE`'s memory), the result apart from the
word and from the links' static empty group, from the read-only constants and from the vtable's
word (`Mem::spread` may write the result, and its callees read those after);
the word `v`; the strings `ExecError::new` reads (`ErrConstsAt`); the program's sites
(`ProgSitesAt`), whose reads `R`, which take in the strings, are mapped, none of the
runtime's, apart from the `Mem`'s regions, the result and the stack, and off `TABLE`'s memory
(`Mem::spread` calls `Mem::conflict` after `Mem::grow`, which may write it). -/
def ErrArgs [Kraken.Labels] (σ : RtState) (S : Nat) (ma : BitVec 64) (hm : MemHdrs) (x : Mem GPow)
    (tb : Option GPowHdr) (v : E) (m : MachineData) : Prop :=
  OutOk σ m S (reg m .rdi) errBytes ∧ OutOk σ m S (reg m .rcx) 24 ∧
    (∀ r ∈ memRegions ma hm x, Apart (reg m .rdi) errBytes r.1 r.2 ∧ Apart (reg m .rcx) 24 r.1 r.2) ∧
    OffTable tb [(reg m .rdi, errBytes)] ∧ OffTable tb [(reg m .rcx, 24)] ∧
    (hm.t.mask = 0 → Apart hm.ctrl 16 (reg m .rdi) errBytes) ∧
    Apart (reg m .rdi) errBytes (reg m .rcx) 24 ∧ ConstsOff [(reg m .rdi, errBytes)] ∧
    Apart (addrOf vtableLabel + 32#64) 8 (reg m .rdi) errBytes ∧ WordE m.dmem (reg m .rcx) v ∧
    ErrConstsAt σ m S ∧ ∃ R : BitVec 64 → Prop, ProgSitesAt m.dmem ma R ∧
    (∀ q, InRegions errConstRegions q → R q) ∧ ∀ q, R q → ¬ σ.own q ∧ (m.dmem.get? q).isSome ∧
      ¬ InRegions (memRegions ma hm x) q ∧ ¬ InRange (reg m .rdi) errBytes q ∧
      ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) q ∧ ¬ TableMem tb q

/-- **`Mem::link`'s constant pools** (`memLinkPools`), for a call with `S` bytes of stack on the
regions `rs`: their bytes, 16-aligned, read-only data off the stack and off `TABLE`'s memory
(`Mem::grow` may write it), none the runtime's, apart from `rs`. -/
def LinkPoolsOk [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat) (rs : List Region)
    (tb : Option GPowHdr) : Prop :=
  ProverAsm.Runtime.HashTable.PoolsAt m.dmem memLinkPools ∧
    OffTable tb (ProverAsm.Runtime.HashTable.poolRegions memLinkPools) ∧
    ∀ r ∈ ProverAsm.Runtime.HashTable.poolRegions memLinkPools, ConstArea σ m S r.1 r.2 ∧
      ∀ q ∈ rs, Apart r.1 r.2 q.1 q.2

end

end ProverX64V3Clmul.Execute.WalkMem
