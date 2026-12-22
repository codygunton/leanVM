module

public import ProverX64V3Clmul.Trace.Append.PubLeaves
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.PubTbl

/-!
# The tables' walks of the publication, checked (x86-64)

Each table's walks of its publication and wake loop give the leaves `PubLeaves.lean` lists
(`sym_walk`, checked by the kernel): `Tbl.wPub` (but `XOR`'s: `Tbl.wXpre`, `Tbl.wXpost`),
`Tbl.wLock`, `Tbl.wCall`, `Tbl.wWset`, `Tbl.wWake`, `Tbl.wPark`, `Tbl.wWoke`.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

sym_walk mulPPubW := run Tbl.mul.pseg (jumpTable Tbl.mul.pseg) Tbl.mul.cutsP 0 (pubS .mul)
sym_walk setPPubW := run Tbl.set.pseg (jumpTable Tbl.set.pseg) Tbl.set.cutsP 0 (pubS .set)
sym_walk derefPPubW := run Tbl.deref.pseg (jumpTable Tbl.deref.pseg) Tbl.deref.cutsP 0 (pubS .deref)
sym_walk jumpPPubW := run Tbl.jump.pseg (jumpTable Tbl.jump.pseg) Tbl.jump.cutsP 0 (pubS .jump)
sym_walk kecPPubW := run Tbl.kec.pseg (jumpTable Tbl.kec.pseg) Tbl.kec.cutsP 0 (pubS .kec)
sym_walk xorPXpreW := run Tbl.xor.pseg (jumpTable Tbl.xor.pseg) Tbl.xor.cutsP 0 headS
sym_walk xorPXpostW := run Tbl.xor.pseg (jumpTable Tbl.xor.pseg) Tbl.xor.cutsP Tbl.xTls (pubS .xor)
sym_walk xorPLockW := run Tbl.xor.pseg (jumpTable Tbl.xor.pseg) Tbl.xor.cutsP Tbl.xor.pPool lockS
sym_walk mulPLockW := run Tbl.mul.pseg (jumpTable Tbl.mul.pseg) Tbl.mul.cutsP Tbl.mul.pPool lockS
sym_walk setPLockW := run Tbl.set.pseg (jumpTable Tbl.set.pseg) Tbl.set.cutsP Tbl.set.pPool lockS
sym_walk derefPLockW := run Tbl.deref.pseg (jumpTable Tbl.deref.pseg) Tbl.deref.cutsP Tbl.deref.pPool lockS
sym_walk jumpPLockW := run Tbl.jump.pseg (jumpTable Tbl.jump.pseg) Tbl.jump.cutsP Tbl.jump.pPool lockS
sym_walk kecPLockW := run Tbl.kec.pseg (jumpTable Tbl.kec.pseg) Tbl.kec.cutsP Tbl.kec.pPool lockS
sym_walk xorPCallW := run Tbl.xor.pseg (jumpTable Tbl.xor.pseg) Tbl.xor.cutsP Tbl.xor.pCall headS
sym_walk mulPCallW := run Tbl.mul.pseg (jumpTable Tbl.mul.pseg) Tbl.mul.cutsP Tbl.mul.pCall headS
sym_walk setPCallW := run Tbl.set.pseg (jumpTable Tbl.set.pseg) Tbl.set.cutsP Tbl.set.pCall headS
sym_walk derefPCallW := run Tbl.deref.pseg (jumpTable Tbl.deref.pseg) Tbl.deref.cutsP Tbl.deref.pCall headS
sym_walk jumpPCallW := run Tbl.jump.pseg (jumpTable Tbl.jump.pseg) Tbl.jump.cutsP Tbl.jump.pCall headS
sym_walk kecPCallW := run Tbl.kec.pseg (jumpTable Tbl.kec.pseg) Tbl.kec.cutsP Tbl.kec.pCall headS
sym_walk xorPWsetW := run Tbl.xor.wseg (jumpTable Tbl.xor.wseg) cutsW 0 (wake0S .xor)
sym_walk mulPWsetW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 0 (wake0S .mul)
sym_walk setPWsetW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 0 (wake0S .set)
sym_walk derefPWsetW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 0 (wake0S .deref)
sym_walk jumpPWsetW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 0 (wake0S .jump)
sym_walk kecPWsetW := run Tbl.kec.wseg (jumpTable Tbl.kec.wseg) cutsW 0 (wake0S .kec)
sym_walk xorPWakeW := run Tbl.xor.wseg (jumpTable Tbl.xor.wseg) cutsW 11 (wakeS .xor)
sym_walk mulPWakeW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 11 (wakeS .mul)
sym_walk setPWakeW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 11 (wakeS .set)
sym_walk derefPWakeW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 11 (wakeS .deref)
sym_walk jumpPWakeW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 11 (wakeS .jump)
sym_walk kecPWakeW := run Tbl.kec.wseg (jumpTable Tbl.kec.wseg) cutsW 11 (wakeS .kec)
sym_walk xorPParkW := run Tbl.xor.wseg (jumpTable Tbl.xor.wseg) cutsW 18 (parkS .xor)
sym_walk mulPParkW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 18 (parkS .mul)
sym_walk setPParkW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 18 (parkS .set)
sym_walk derefPParkW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 18 (parkS .deref)
sym_walk jumpPParkW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 18 (parkS .jump)
sym_walk kecPParkW := run Tbl.kec.wseg (jumpTable Tbl.kec.wseg) cutsW 18 (parkS .kec)
sym_walk xorPWokeW := run Tbl.xor.wseg (jumpTable Tbl.xor.wseg) cutsW 30 (init [])
sym_walk mulPWokeW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 30 (init [])
sym_walk setPWokeW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 30 (init [])
sym_walk derefPWokeW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 30 (init [])
sym_walk jumpPWokeW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 30 (init [])
sym_walk kecPWokeW := run Tbl.kec.wseg (jumpTable Tbl.kec.wseg) cutsW 30 (init [])

@[expose] public section

namespace Tbl

theorem wPub : ∀ t : Tbl, t ≠ .xor → run t.pseg (jumpTable t.pseg) t.cutsP 0 (pubS t) = some t.pub
  | .mul, _ => mulPPubW.trans rfl
  | .set, _ => setPPubW.trans rfl
  | .deref, _ => derefPPubW.trans rfl
  | .jump, _ => jumpPPubW.trans rfl
  | .kec, _ => kecPPubW.trans rfl
  | .xor, h => absurd rfl h

theorem wXpre : run Tbl.xor.pseg (jumpTable Tbl.xor.pseg) Tbl.xor.cutsP 0 headS = some Tbl.xor.xpre :=
  xorPXpreW.trans rfl

theorem wXpost : run Tbl.xor.pseg (jumpTable Tbl.xor.pseg) Tbl.xor.cutsP Tbl.xTls (pubS .xor) = some Tbl.xor.xpost :=
  xorPXpostW.trans rfl

theorem wLock : ∀ t : Tbl, run t.pseg (jumpTable t.pseg) t.cutsP t.pPool lockS = some t.lock
  | .xor => xorPLockW.trans rfl
  | .mul => mulPLockW.trans rfl
  | .set => setPLockW.trans rfl
  | .deref => derefPLockW.trans rfl
  | .jump => jumpPLockW.trans rfl
  | .kec => kecPLockW.trans rfl

theorem wCall : ∀ t : Tbl, run t.pseg (jumpTable t.pseg) t.cutsP t.pCall headS = some t.call
  | .xor => xorPCallW.trans rfl
  | .mul => mulPCallW.trans rfl
  | .set => setPCallW.trans rfl
  | .deref => derefPCallW.trans rfl
  | .jump => jumpPCallW.trans rfl
  | .kec => kecPCallW.trans rfl

theorem wWset : ∀ t : Tbl, run t.wseg (jumpTable t.wseg) cutsW 0 (wake0S t) = some t.wset
  | .xor => xorPWsetW.trans rfl
  | .mul => mulPWsetW.trans rfl
  | .set => setPWsetW.trans rfl
  | .deref => derefPWsetW.trans rfl
  | .jump => jumpPWsetW.trans rfl
  | .kec => kecPWsetW.trans rfl

theorem wWake : ∀ t : Tbl, run t.wseg (jumpTable t.wseg) cutsW 11 (wakeS t) = some t.wake
  | .xor => xorPWakeW.trans rfl
  | .mul => mulPWakeW.trans rfl
  | .set => setPWakeW.trans rfl
  | .deref => derefPWakeW.trans rfl
  | .jump => jumpPWakeW.trans rfl
  | .kec => kecPWakeW.trans rfl

theorem wPark : ∀ t : Tbl, run t.wseg (jumpTable t.wseg) cutsW 18 (parkS t) = some t.park
  | .xor => xorPParkW.trans rfl
  | .mul => mulPParkW.trans rfl
  | .set => setPParkW.trans rfl
  | .deref => derefPParkW.trans rfl
  | .jump => jumpPParkW.trans rfl
  | .kec => kecPParkW.trans rfl

theorem wWoke : ∀ t : Tbl, run t.wseg (jumpTable t.wseg) cutsW 30 (init []) = some t.woke
  | .xor => xorPWokeW.trans rfl
  | .mul => mulPWokeW.trans rfl
  | .set => setPWokeW.trans rfl
  | .deref => derefPWokeW.trans rfl
  | .jump => jumpPWokeW.trans rfl
  | .kec => kecPWokeW.trans rfl

end Tbl

end

end ProverX64V3Clmul.Trace.Append
