module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EndLeaves
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EndLeaves
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::spread` (x86-64): the store's leaves

The leaves of the walks of a linked cell's store (`StoreOk`) and of its conflict (`StoreErr`):

- `wElem` (`144`): the cell `p` (R14) read from the moved `Vec`; `Mem::grow(self, p)` when
  `used ≤ p` (back at `213`, `wGrown` to `149`);
- `wBound` (`149`): the page's index against the page table's length, the bounds panic past it;
  `wPage` (`157`): the page's pointer; `wCell` (`159`): the cell, its state `2` and a lane not
  `v`'s to `Mem::conflict` (back at `196`), else `v` and the state `2` stored, AL whether it was
  linked (`180`);
- `wLinked` (`180`): not linked to `140`; linked, `grow_one` of the stack when full (back at `188`,
  `wGrew` to `137`), `wPush` (`137`) the cell pushed; `wNext` (`140`): R13 `4` up, to `215` at the
  moved `Vec`'s end, else `144`;
- `wConf` (`196`): the error's tag word against `-1` (no error, to `180`), the error moved down the
  frame, to `238`; `wErr` (`238`): the error copied to `out`, the moved `Vec` freed;
  `wErrEnd` (`253`): the pushed registers popped, `ret` or the tail call of `free` of the stack.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread

set_option Elab.async false

public section

sym_walk wElem := run code (jumpTable code) cuts 144 elemS
sym_walk wGrown := run code (jumpTable code) cuts 213 plainS
sym_walk wBound := run code (jumpTable code) cuts 149 plainS
sym_walk wPage := run code (jumpTable code) cuts 157 pageS
sym_walk wCell := run code (jumpTable code) cuts 159 cellS
sym_walk wLinked := run code (jumpTable code) cuts 180 plainS
sym_walk wGrew := run code (jumpTable code) cuts 188 plainS
sym_walk wPush := run code (jumpTable code) cuts 137 pushS
sym_walk wNext := run code (jumpTable code) cuts 140 plainS
sym_walk wConf := run code (jumpTable code) cuts 196 plainS
sym_walk wErr := run code (jumpTable code) cuts 238 outS
sym_walk wErrEnd := run code (jumpTable code) cuts 253 freeS

end

@[expose] public section

/-- The cell, a `u32` from the moved `Vec` (region 3 of `elemS`). -/
def cellP : Sym := .load 3 0 4

/-- `used ≤ p`. -/
def usedLe : SBool :=
  (SBool.cmp .ult .W64 (.load 1 736 8) cellP).or (SBool.cmp .eq .W64 (.load 1 736 8) cellP)

/-- The page's index, `p >> 16` on 32 bits. -/
def pageIdx : Sym := .bin .shr .W32 (.un .trunc .W32 (.reg .r14)) (.lit 16)

/-- The page past the page table's length. -/
def pagePast : SBool := (SBool.cmp .ult .W64 pageIdx (.load 1 16 8)).not

/-- The cell's state byte. -/
def stB : Sym := .un (.zext .W8) .W32 (.load 3 28 1)

/-- The cell not written. -/
def notW : SBool := (SBool.cmp .eq .W8 stB (.lit 2)).not

/-- The cell's lane at `o` not `v`'s in the frame at `f`. -/
def laneNe (o f : Nat) : SBool := (SBool.cmp .eq .W64 (.load 3 o 8) (.load 0 f 8)).not

/-- The cell's writes: the state `2`, `v`'s lanes from region 2. -/
def cellW : List Write :=
  [⟨3, 28, 1, .lit 2⟩, ⟨3, 8, 8, .load 2 8 8⟩, ⟨3, 0, 8, .load 2 0 8⟩, ⟨3, 16, 8, .load 2 16 8⟩]

/-- AL after the store: whether the state was `1`. -/
def linkedA : Sym :=
  .bin .merge .W8 (.bin .add .W64 (.reg .rdx) (.reg .rcx))
    (.ite (.cmp .eq .W8 stB (.lit 1)) (.lit 1) (.lit 0))

/-- Not linked: AL not `1`. -/
def notL : SBool := (SBool.cmp .eq .W8 (.reg .rax) (.lit 1)).not

/-- The stack not full: RBP not its capacity. -/
def notFull : SBool := (SBool.cmp .eq .W64 (.reg .rbp) (.load 0 32 8)).not

/-- The moved `Vec`'s end: RBX `R13 + 4`. -/
def atEnd : SBool := .cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 4) (.reg .r13))

/-- The returned error's tag word `-1`: no error. -/
def noErr : SBool := .cmp .eq .W64 (.load 0 200 8) (.lit 18446744073709551615)

/-- A capacity at frame offset `o` zero. -/
def capZ (o : Nat) : SBool := .cmp .eq .W64 (.load 0 o 8) (.lit 0)

/-- A call leaf of the body at the frame's base: RSP at frame offset `0`, R12 the `Mem`, R15 `v`,
only the return address written. -/
def callOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .r12 == some (.ptr 1 0) &&
    S.reg .r15 == some (.ptr 2 0) && S.mem == [⟨0, 0, 8, .retAddr⟩]

theorem wElem_eq : run code (jumpTable code) cuts 144 elemS = some
    [⟨[(usedLe, true)], wElem.S0, .call memGrowLabel 213⟩, ⟨[(usedLe, false)], wElem.S1, .at 149⟩] := by
  rw [wElem]; rfl

theorem wElem_S0 : callOk wElem.S0 = true ∧ wElem.S0.reg .rdi = some (.ptr 1 0) ∧
    wElem.S0.reg .rsi = some cellP ∧ wElem.S0.reg .r14 = some cellP ∧
    keepsAll wElem.S0 [.rbx, .rbp, .r13] = true := by
  decide +kernel

theorem wElem_S1 : bodyOk wElem.S1 = true ∧ wElem.S1.reg .r14 = some cellP ∧
    keepsAll wElem.S1 [.rbx, .rbp, .r13] = true ∧ wElem.S1.mem = [] := by
  decide +kernel

theorem wGrown_eq : run code (jumpTable code) cuts 213 plainS = some [⟨[], wGrown.S0, .at 149⟩] := by
  rw [wGrown]

theorem wGrown_S0 : bodyOk wGrown.S0 = true ∧ keepsAll wGrown.S0 [.rbx, .rbp, .r13] = true ∧
    keepsAll wGrown.S0 [.r14] = true ∧
    wGrown.S0.mem = [] := by
  decide +kernel

theorem wBound_eq : run code (jumpTable code) cuts 149 plainS = some
    [⟨[(pagePast, true)], wBound.S0,
      .call "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check" 271⟩,
     ⟨[(pagePast, false)], wBound.S1, .at 157⟩] := by
  rw [wBound]; rfl

theorem wBound_S1 : bodyOk wBound.S1 = true ∧ wBound.S1.reg .rax = some (.load 1 8 8) ∧
    wBound.S1.reg .rcx = some (.un (.zext .W16) .W32 (.reg .r14)) ∧
    wBound.S1.reg .rdi = some pageIdx ∧
    keepsAll wBound.S1 [.rbx, .rbp, .r13, .r14] = true ∧ wBound.S1.mem = [] := by
  decide +kernel

theorem wPage_eq : run code (jumpTable code) cuts 157 pageS = some [⟨[], wPage.S0, .at 159⟩] := by
  rw [wPage]

theorem wPage_S0 : bodyOk wPage.S0 = true ∧ wPage.S0.reg .rdx = some (.load 3 0 8) ∧
    wPage.S0.reg .rcx = some (.bin .shl .W32 (.reg .rcx) (.lit 5)) ∧
    keepsAll wPage.S0 [.rbx, .rbp, .r13, .r14] = true ∧ wPage.S0.mem = [] := by
  decide +kernel

theorem wCell_eq : run code (jumpTable code) cuts 159 cellS = some
    [⟨[(notW, true)], wCell.S0, .at 180⟩,
     ⟨[(laneNe 0 96, true), (notW, false)], wCell.S1, .call memConflictLabel 196⟩,
     ⟨[(laneNe 8 88, true), (laneNe 0 96, false), (notW, false)], wCell.S2,
       .call memConflictLabel 196⟩,
     ⟨[(laneNe 16 80, true), (laneNe 8 88, false), (laneNe 0 96, false), (notW, false)], wCell.S3,
       .call memConflictLabel 196⟩,
     ⟨[(laneNe 16 80, false), (laneNe 8 88, false), (laneNe 0 96, false), (notW, false)], wCell.S0,
       .at 180⟩] := by
  rw [wCell]; rfl

theorem wCell_S0 : bodyOk wCell.S0 = true ∧ wCell.S0.reg .rax = some linkedA ∧
    keepsAll wCell.S0 [.rbx, .rbp, .r13, .r14] = true ∧ wCell.S0.mem = cellW := by
  decide +kernel

/-- A conflict leaf: the call of `Mem::conflict(frame + 200, self, p, v)`. -/
def confOk (S : SState) : Bool :=
  callOk S && S.reg .rdi == some (.ptr 0 200) && S.reg .rsi == some (.ptr 1 0) &&
    S.reg .rdx == some (.un .trunc .W32 (.reg .r14)) && S.reg .rcx == some (.ptr 2 0) &&
    keepsAll S [.rbx, .rbp, .r13, .r14]

theorem wCell_conf : confOk wCell.S1 = true ∧ confOk wCell.S2 = true ∧ confOk wCell.S3 = true := by
  decide +kernel

theorem wLinked_eq : run code (jumpTable code) cuts 180 plainS = some
    [⟨[(notL, true)], wLinked.S0, .at 140⟩,
     ⟨[(notFull, true), (notL, false)], wLinked.S1, .at 137⟩,
     ⟨[(notFull, false), (notL, false)], wLinked.S2, .call u32GrowOneLabel 188⟩] := by
  rw [wLinked]; rfl

theorem wLinked_S0 : bodyOk wLinked.S0 = true ∧
    keepsAll wLinked.S0 [.rbx, .rbp, .r13, .r14] = true ∧ wLinked.S0.mem = [] := by
  decide +kernel

theorem wLinked_S1 : bodyOk wLinked.S1 = true ∧ wLinked.S1.reg .rax = some (.load 0 16 8) ∧
    keepsAll wLinked.S1 [.rbx, .rbp, .r13, .r14] = true ∧ wLinked.S1.mem = [] := by
  decide +kernel

theorem wLinked_S2 : callOk wLinked.S2 = true ∧ wLinked.S2.reg .rdi = some (.ptr 0 32) ∧
    keepsAll wLinked.S2 [.rbx, .rbp, .r13, .r14] = true := by
  decide +kernel

theorem wGrew_eq : run code (jumpTable code) cuts 188 plainS = some [⟨[], wGrew.S0, .at 137⟩] := by
  rw [wGrew]

theorem wGrew_S0 : bodyOk wGrew.S0 = true ∧ wGrew.S0.reg .rax = some (.load 0 40 8) ∧
    keepsAll wGrew.S0 [.rbx, .rbp, .r13, .r14] = true ∧
    wGrew.S0.mem = [⟨0, 16, 8, .load 0 40 8⟩] := by
  decide +kernel

theorem wPush_eq : run code (jumpTable code) cuts 137 pushS = some [⟨[], wPush.S0, .at 140⟩] := by
  rw [wPush]

theorem wPush_S0 : bodyOk wPush.S0 = true ∧
    wPush.S0.reg .rbp = some (.bin .add .W64 (.reg .rbp) (.lit 1)) ∧
    keepsAll wPush.S0 [.rbx, .r13, .r14] = true ∧
    wPush.S0.mem = [⟨0, 48, 8, .bin .add .W64 (.reg .rbp) (.lit 1)⟩,
      ⟨3, 0, 4, .un .trunc .W32 (.reg .r14)⟩] := by
  decide +kernel

theorem wNext_eq : run code (jumpTable code) cuts 140 plainS = some
    [⟨[(atEnd, true)], wNext.S0, .at 215⟩, ⟨[(atEnd, false)], wNext.S0, .at 144⟩] := by
  rw [wNext]; rfl

theorem wNext_S0 : bodyOk wNext.S0 = true ∧
    wNext.S0.reg .r13 = some (.bin .add .W64 (.lit 4) (.reg .r13)) ∧
    keepsAll wNext.S0 [.rbx, .rbp] = true ∧ wNext.S0.mem = [] := by
  decide +kernel

theorem wConf_eq : run code (jumpTable code) cuts 196 plainS = some
    [⟨[(noErr, true)], wConf.S0, .at 180⟩, ⟨[(noErr, false)], wConf.S0, .at 238⟩] := by
  rw [wConf]; rfl

/-- The error moved down the frame: its bytes from `201` (`8` up to `104`) to `104`. -/
def confW : List Write :=
  [⟨0, 191, 8, .load 0 296 8⟩, ⟨0, 183, 8, .load 0 288 8⟩, ⟨0, 175, 8, .load 0 280 8⟩,
    ⟨0, 167, 8, .load 0 272 8⟩, ⟨0, 160, 8, .load 0 265 8⟩, ⟨0, 152, 8, .load 0 257 8⟩,
    ⟨0, 144, 8, .load 0 249 8⟩, ⟨0, 136, 8, .load 0 241 8⟩, ⟨0, 128, 8, .load 0 233 8⟩,
    ⟨0, 120, 8, .load 0 225 8⟩, ⟨0, 112, 8, .load 0 217 8⟩, ⟨0, 104, 8, .load 0 209 8⟩]

theorem wConf_S0 : bodyOk wConf.S0 = true ∧ wConf.S0.reg .rcx = some (.load 0 200 8) ∧
    wConf.S0.reg .rax = some (.un (.zext .W8) .W32 (.load 0 208 1)) ∧
    keepsAll wConf.S0 [.rbx, .rbp, .r13, .r14] = true ∧ wConf.S0.mem = confW := by
  decide +kernel

theorem wErr_eq : run code (jumpTable code) cuts 238 outS = some
    [⟨[(capZ 8, true)], wErr.S0, .at 253⟩, ⟨[(capZ 8, false)], wErr.S1, .callAt (.load 4 0 8) 253⟩] := by
  rw [wErr]; rfl

/-- The error copied to `out` (region 3): the tag word, the tag byte, the 96 bytes after. -/
def errW : List Write :=
  [⟨3, 8, 1, .un .trunc .W8 (.reg .rax)⟩, ⟨3, 0, 8, .reg .rcx⟩, ⟨3, 33, 8, .load 0 128 8⟩,
    ⟨3, 25, 8, .load 0 120 8⟩, ⟨3, 17, 8, .load 0 112 8⟩, ⟨3, 9, 8, .load 0 104 8⟩,
    ⟨3, 65, 8, .load 0 160 8⟩, ⟨3, 57, 8, .load 0 152 8⟩, ⟨3, 49, 8, .load 0 144 8⟩,
    ⟨3, 41, 8, .load 0 136 8⟩, ⟨3, 96, 8, .load 0 191 8⟩, ⟨3, 88, 8, .load 0 183 8⟩,
    ⟨3, 80, 8, .load 0 175 8⟩, ⟨3, 72, 8, .load 0 167 8⟩]

theorem wErr_S0 : bodyOk wErr.S0 = true ∧ wErr.S0.mem = errW ∧
    keepsAll wErr.S0 [.rbp] = true := by
  decide +kernel

theorem wErr_S1 : wErr.S1.reg .rsp = some (.ptr 0 0) ∧ wErr.S1.reg .r12 = some (.ptr 1 0) ∧
    wErr.S1.reg .r15 = some (.ptr 2 0) ∧ wErr.S1.reg .rdi = some (.load 0 24 8) ∧
    keepsAll wErr.S1 [.rbp] = true ∧ wErr.S1.mem = ⟨0, 0, 8, .retAddr⟩ :: errW := by
  decide +kernel

theorem wErrEnd_eq : run code (jumpTable code) cuts 253 freeS = some
    [⟨[((capZ 32).not, true)], wErrEnd.S0, .jmpAt (.load 3 0 8)⟩,
     ⟨[((capZ 32).not, false)], wErrEnd.S1, .ret (.load 0 352 8)⟩] := by
  rw [wErrEnd]; rfl

theorem wErrEnd_S0 : popsOk wErrEnd.S0 = true ∧ wErrEnd.S0.reg .rsp = some (.ptr 0 352) ∧
    wErrEnd.S0.reg .rdi = some (.load 0 16 8) ∧ wErrEnd.S0.mem = [] := by
  decide +kernel

theorem wErrEnd_S1 : popsOk wErrEnd.S1 = true ∧ wErrEnd.S1.reg .rsp = some (.ptr 0 360) ∧
    wErrEnd.S1.mem = [] := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
