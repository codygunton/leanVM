module

public import ProverX64V3Clmul.Trace.Append.PubLeaves
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.PubTbl

/-!
# The tables' walks of the publication, checked (x86-64)

Each table's walks of its publication and wake loop give the leaves `PubLeaves.lean` lists
(`sym_walk`, checked by the kernel): `Tbl.wPub`, `Tbl.wLock`, `Tbl.wCall`, `Tbl.wWset`, `Tbl.wWake`,
`Tbl.wPark`, `Tbl.wWoke`.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

sym_walk mulPPubW := run Tbl.mul.pseg (jumpTable Tbl.mul.pseg) Tbl.mul.cutsP 0 pubS
sym_walk setPPubW := run Tbl.set.pseg (jumpTable Tbl.set.pseg) Tbl.set.cutsP 0 pubS
sym_walk derefPPubW := run Tbl.deref.pseg (jumpTable Tbl.deref.pseg) Tbl.deref.cutsP 0 pubS
sym_walk jumpPPubW := run Tbl.jump.pseg (jumpTable Tbl.jump.pseg) Tbl.jump.cutsP 0 pubS
sym_walk mulPLockW := run Tbl.mul.pseg (jumpTable Tbl.mul.pseg) Tbl.mul.cutsP Tbl.mul.pPool lockS
sym_walk setPLockW := run Tbl.set.pseg (jumpTable Tbl.set.pseg) Tbl.set.cutsP Tbl.set.pPool lockS
sym_walk derefPLockW := run Tbl.deref.pseg (jumpTable Tbl.deref.pseg) Tbl.deref.cutsP Tbl.deref.pPool lockS
sym_walk jumpPLockW := run Tbl.jump.pseg (jumpTable Tbl.jump.pseg) Tbl.jump.cutsP Tbl.jump.pPool lockS
sym_walk mulPCallW := run Tbl.mul.pseg (jumpTable Tbl.mul.pseg) Tbl.mul.cutsP Tbl.mul.pCall headS
sym_walk setPCallW := run Tbl.set.pseg (jumpTable Tbl.set.pseg) Tbl.set.cutsP Tbl.set.pCall headS
sym_walk derefPCallW := run Tbl.deref.pseg (jumpTable Tbl.deref.pseg) Tbl.deref.cutsP Tbl.deref.pCall headS
sym_walk jumpPCallW := run Tbl.jump.pseg (jumpTable Tbl.jump.pseg) Tbl.jump.cutsP Tbl.jump.pCall headS
sym_walk mulPWsetW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 0 wake0S
sym_walk setPWsetW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 0 wake0S
sym_walk derefPWsetW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 0 wake0S
sym_walk jumpPWsetW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 0 wake0S
sym_walk mulPWakeW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 11 wakeS
sym_walk setPWakeW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 11 wakeS
sym_walk derefPWakeW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 11 wakeS
sym_walk jumpPWakeW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 11 wakeS
sym_walk mulPParkW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 18 parkS
sym_walk setPParkW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 18 parkS
sym_walk derefPParkW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 18 parkS
sym_walk jumpPParkW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 18 parkS
sym_walk mulPWokeW := run Tbl.mul.wseg (jumpTable Tbl.mul.wseg) cutsW 30 (init [])
sym_walk setPWokeW := run Tbl.set.wseg (jumpTable Tbl.set.wseg) cutsW 30 (init [])
sym_walk derefPWokeW := run Tbl.deref.wseg (jumpTable Tbl.deref.wseg) cutsW 30 (init [])
sym_walk jumpPWokeW := run Tbl.jump.wseg (jumpTable Tbl.jump.wseg) cutsW 30 (init [])

@[expose] public section

namespace Tbl

theorem wPub : ∀ t : Tbl, t.PubStd → run t.pseg (jumpTable t.pseg) t.cutsP 0 pubS = some t.pub
  | .mul, _ => mulPPubW.trans rfl
  | .set, _ => setPPubW.trans rfl
  | .deref, _ => derefPPubW.trans rfl
  | .jump, _ => jumpPPubW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

theorem wLock : ∀ t : Tbl, t.PubStd → run t.pseg (jumpTable t.pseg) t.cutsP t.pPool lockS = some t.lock
  | .mul, _ => mulPLockW.trans rfl
  | .set, _ => setPLockW.trans rfl
  | .deref, _ => derefPLockW.trans rfl
  | .jump, _ => jumpPLockW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

theorem wCall : ∀ t : Tbl, t.PubStd → run t.pseg (jumpTable t.pseg) t.cutsP t.pCall headS = some t.call
  | .mul, _ => mulPCallW.trans rfl
  | .set, _ => setPCallW.trans rfl
  | .deref, _ => derefPCallW.trans rfl
  | .jump, _ => jumpPCallW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

theorem wWset : ∀ t : Tbl, t.PubStd → run t.wseg (jumpTable t.wseg) cutsW 0 wake0S = some t.wset
  | .mul, _ => mulPWsetW.trans rfl
  | .set, _ => setPWsetW.trans rfl
  | .deref, _ => derefPWsetW.trans rfl
  | .jump, _ => jumpPWsetW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

theorem wWake : ∀ t : Tbl, t.PubStd → run t.wseg (jumpTable t.wseg) cutsW 11 wakeS = some t.wake
  | .mul, _ => mulPWakeW.trans rfl
  | .set, _ => setPWakeW.trans rfl
  | .deref, _ => derefPWakeW.trans rfl
  | .jump, _ => jumpPWakeW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

theorem wPark : ∀ t : Tbl, t.PubStd → run t.wseg (jumpTable t.wseg) cutsW 18 parkS = some t.park
  | .mul, _ => mulPParkW.trans rfl
  | .set, _ => setPParkW.trans rfl
  | .deref, _ => derefPParkW.trans rfl
  | .jump, _ => jumpPParkW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

theorem wWoke : ∀ t : Tbl, t.PubStd → run t.wseg (jumpTable t.wseg) cutsW 30 (init []) = some t.woke
  | .mul, _ => mulPWokeW.trans rfl
  | .set, _ => setPWokeW.trans rfl
  | .deref, _ => derefPWokeW.trans rfl
  | .jump, _ => jumpPWokeW.trans rfl
  | .xor, h | .kec, h => by simp [PubStd] at h

end Tbl

end

end ProverX64V3Clmul.Trace.Append
