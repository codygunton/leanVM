module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The program's sites (x86-64)

`Program::site_at`'s reads, which `ExecError::new` makes an error's site from: the program's sites
at an address (`SitesAt`) and the bytes they occupy (`sitesFoot`). `walk::<Segment>`'s and the
segment worker's preconditions state them (`SegRun.SegWalkPre.sites`, `SegRun.WorkerPre.sites`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The program's sites at `p`** (`Program::site_at`'s reads): the 40 bytes from `p + 32`
(`fn_ranges`' pointer at `32` and length at `40`, `src_lines`' capacity, pointer and length at
`48`, `56`, `64`), mapped and not wrapping; the functions' slice (32-byte entries, the name's
pointer at `8` and length at `16`, below `2^63`) and the lines' slice (`u32`s), each mapped and not
wrapping, and each function's name mapped and not wrapping. -/
def SitesAt (d : DataMem) (p : BitVec 64) : Prop :=
  ∃ fp fl lp ll : Nat, WordAt d (p + 32#64) 8 fp ∧ WordAt d (p + 40#64) 8 fl ∧
    WordAt d (p + 56#64) 8 lp ∧ WordAt d (p + 64#64) 8 ll ∧
    Mapped d (p + 32#64) 40 ∧ NoWrap (p + 32#64) 40 ∧
    Mapped d (BitVec.ofNat 64 fp) (32 * fl) ∧ NoWrap (BitVec.ofNat 64 fp) (32 * fl) ∧
    Mapped d (BitVec.ofNat 64 lp) (4 * ll) ∧ NoWrap (BitVec.ofNat 64 lp) (4 * ll) ∧
    ∀ i < fl, ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
      WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧ sl < 2 ^ 63 ∧
      Mapped d (BitVec.ofNat 64 sp) sl ∧ NoWrap (BitVec.ofNat 64 sp) sl

/-- **The bytes the program's sites at `p` occupy** in `d` (`SitesAt`'s reads): the 40 bytes from
`32`; the functions' and the lines' slices; each function's name pointer and length words and the
name's bytes. -/
def sitesFoot (d : DataMem) (p q : BitVec 64) : Prop :=
  (∃ j < 40, q = p + 32#64 + BitVec.ofNat 64 j) ∨
  ∃ fp fl lp ll : Nat, WordAt d (p + 32#64) 8 fp ∧ WordAt d (p + 40#64) 8 fl ∧
    WordAt d (p + 56#64) 8 lp ∧ WordAt d (p + 64#64) 8 ll ∧
    ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
     (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
     ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
       (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
       ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
         WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
         ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j)

end

end ProverX64V3Clmul.Execute.SegWalk
