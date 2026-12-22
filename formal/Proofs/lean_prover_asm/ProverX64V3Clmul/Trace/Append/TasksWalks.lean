module

public import ProverX64V3Clmul.Trace.Append.TasksLeaves
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Tbl

/-!
# The tables' walks of the tasks' loop, checked (x86-64)

Each table's walks of the tasks' loop give the leaves `TasksLeaves.lean` lists (`sym_walk`, checked
by the kernel): `Tbl.wEnt`, `Tbl.wOut`, `Tbl.wHead`, `Tbl.wPost`, `Tbl.wBody`.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

sym_walk mulTEntW := run Tbl.mul.tseg (jumpTable Tbl.mul.tseg) Tbl.mul.cutsT Tbl.mul.iEnt Tbl.mul.entS
sym_walk setTEntW := run Tbl.set.tseg (jumpTable Tbl.set.tseg) Tbl.set.cutsT Tbl.set.iEnt Tbl.set.entS
sym_walk derefTEntW := run Tbl.deref.tseg (jumpTable Tbl.deref.tseg) Tbl.deref.cutsT Tbl.deref.iEnt Tbl.deref.entS
sym_walk jumpTEntW := run Tbl.jump.tseg (jumpTable Tbl.jump.tseg) Tbl.jump.cutsT Tbl.jump.iEnt Tbl.jump.entS
sym_walk kecTEntW := run Tbl.kec.tseg (jumpTable Tbl.kec.tseg) Tbl.kec.cutsT Tbl.kec.iEnt Tbl.kec.entS
sym_walk xorTOutW := run Tbl.xor.tseg (jumpTable Tbl.xor.tseg) Tbl.xor.cutsT Tbl.xor.iOut Tbl.xor.outS
sym_walk mulTOutW := run Tbl.mul.tseg (jumpTable Tbl.mul.tseg) Tbl.mul.cutsT Tbl.mul.iOut Tbl.mul.outS
sym_walk setTOutW := run Tbl.set.tseg (jumpTable Tbl.set.tseg) Tbl.set.cutsT Tbl.set.iOut Tbl.set.outS
sym_walk derefTOutW := run Tbl.deref.tseg (jumpTable Tbl.deref.tseg) Tbl.deref.cutsT Tbl.deref.iOut Tbl.deref.outS
sym_walk jumpTOutW := run Tbl.jump.tseg (jumpTable Tbl.jump.tseg) Tbl.jump.cutsT Tbl.jump.iOut Tbl.jump.outS
sym_walk kecTOutW := run Tbl.kec.tseg (jumpTable Tbl.kec.tseg) Tbl.kec.cutsT Tbl.kec.iOut Tbl.kec.outS
sym_walk xorTHeadW := run Tbl.xor.tseg (jumpTable Tbl.xor.tseg) Tbl.xor.cutsT Tbl.xor.iHead headS
sym_walk mulTHeadW := run Tbl.mul.tseg (jumpTable Tbl.mul.tseg) Tbl.mul.cutsT Tbl.mul.iHead headS
sym_walk setTHeadW := run Tbl.set.tseg (jumpTable Tbl.set.tseg) Tbl.set.cutsT Tbl.set.iHead headS
sym_walk derefTHeadW := run Tbl.deref.tseg (jumpTable Tbl.deref.tseg) Tbl.deref.cutsT Tbl.deref.iHead headS
sym_walk jumpTHeadW := run Tbl.jump.tseg (jumpTable Tbl.jump.tseg) Tbl.jump.cutsT Tbl.jump.iHead headS
sym_walk kecTHeadW := run Tbl.kec.tseg (jumpTable Tbl.kec.tseg) Tbl.kec.cutsT Tbl.kec.iHead headS
sym_walk xorTPostW := run Tbl.xor.tseg (jumpTable Tbl.xor.tseg) Tbl.xor.cutsT Tbl.xor.iPost headS
sym_walk mulTPostW := run Tbl.mul.tseg (jumpTable Tbl.mul.tseg) Tbl.mul.cutsT Tbl.mul.iPost headS
sym_walk setTPostW := run Tbl.set.tseg (jumpTable Tbl.set.tseg) Tbl.set.cutsT Tbl.set.iPost headS
sym_walk derefTPostW := run Tbl.deref.tseg (jumpTable Tbl.deref.tseg) Tbl.deref.cutsT Tbl.deref.iPost headS
sym_walk jumpTPostW := run Tbl.jump.tseg (jumpTable Tbl.jump.tseg) Tbl.jump.cutsT Tbl.jump.iPost headS
sym_walk kecTPostW := run Tbl.kec.tseg (jumpTable Tbl.kec.tseg) Tbl.kec.cutsT Tbl.kec.iPost headS
sym_walk xorTBodyW := run Tbl.xor.tseg (jumpTable Tbl.xor.tseg) Tbl.xor.cutsT Tbl.xor.iBody Tbl.xor.bodyS
sym_walk mulTBodyW := run Tbl.mul.tseg (jumpTable Tbl.mul.tseg) Tbl.mul.cutsT Tbl.mul.iBody Tbl.mul.bodyS
sym_walk setTBodyW := run Tbl.set.tseg (jumpTable Tbl.set.tseg) Tbl.set.cutsT Tbl.set.iBody Tbl.set.bodyS
sym_walk derefTBodyW := run Tbl.deref.tseg (jumpTable Tbl.deref.tseg) Tbl.deref.cutsT Tbl.deref.iBody Tbl.deref.bodyS
sym_walk jumpTBodyW := run Tbl.jump.tseg (jumpTable Tbl.jump.tseg) Tbl.jump.cutsT Tbl.jump.iBody Tbl.jump.bodyS
sym_walk kecTBodyW := run Tbl.kec.tseg (jumpTable Tbl.kec.tseg) Tbl.kec.cutsT Tbl.kec.iBody Tbl.kec.bodyS

@[expose] public section

namespace Tbl

/-- **The entry's walk** of a table but `XOR`. -/
theorem wEnt : ∀ t : Tbl, t ≠ .xor → run t.tseg (jumpTable t.tseg) t.cutsT t.iEnt t.entS = some t.ent
  | .xor, h => absurd rfl h
  | .mul, _ => mulTEntW.trans rfl
  | .set, _ => setTEntW.trans rfl
  | .deref, _ => derefTEntW.trans rfl
  | .jump, _ => jumpTEntW.trans rfl
  | .kec, _ => kecTEntW.trans rfl

theorem wOut : ∀ t : Tbl, run t.tseg (jumpTable t.tseg) t.cutsT t.iOut t.outS = some t.out
  | .xor => xorTOutW.trans rfl
  | .mul => mulTOutW.trans rfl
  | .set => setTOutW.trans rfl
  | .deref => derefTOutW.trans rfl
  | .jump => jumpTOutW.trans rfl
  | .kec => kecTOutW.trans rfl

theorem wHead : ∀ t : Tbl, run t.tseg (jumpTable t.tseg) t.cutsT t.iHead headS = some t.head
  | .xor => xorTHeadW.trans rfl
  | .mul => mulTHeadW.trans rfl
  | .set => setTHeadW.trans rfl
  | .deref => derefTHeadW.trans rfl
  | .jump => jumpTHeadW.trans rfl
  | .kec => kecTHeadW.trans rfl

theorem wPost : ∀ t : Tbl, run t.tseg (jumpTable t.tseg) t.cutsT t.iPost headS = some t.post
  | .xor => xorTPostW.trans rfl
  | .mul => mulTPostW.trans rfl
  | .set => setTPostW.trans rfl
  | .deref => derefTPostW.trans rfl
  | .jump => jumpTPostW.trans rfl
  | .kec => kecTPostW.trans rfl

theorem wBody : ∀ t : Tbl, run t.tseg (jumpTable t.tseg) t.cutsT t.iBody t.bodyS = some t.body
  | .xor => xorTBodyW.trans rfl
  | .mul => mulTBodyW.trans rfl
  | .set => setTBodyW.trans rfl
  | .deref => derefTBodyW.trans rfl
  | .jump => jumpTBodyW.trans rfl
  | .kec => kecTBodyW.trans rfl

end Tbl

end

end ProverX64V3Clmul.Trace.Append
