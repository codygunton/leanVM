module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, `written(b)`'s walks

One `sym_walk` per cut (`ObsAB.Cuts`), and each edge's check (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE1 := run code jt [PA1.i, panicI] E1.i E1.S
sym_walk wPA1 := run code jt [CA1.i] PA1.i PA1.S
sym_walk wCA1 := run code jt [J.i] CA1.i CA1.S
sym_walk wE2 := run code jt [PA2.i, panicI] E2.i E2.S
sym_walk wPA2 := run code jt [CA.i] PA2.i PA2.S
sym_walk wOA := run code jt [CA.i] OA.i OA.S
sym_walk wCA := run code jt [J.i, GA0.i] CA.i CA.S
sym_walk wGA0 := run code jt [GA.i] GA0.i GA0.S
sym_walk wGA := run code jt [J.i] GA.i GA.S
sym_walk wJ := run code jt [PB1.i, PB2.i, panicI] J.i J.S
sym_walk wPB1 := run code jt [CB1.i] PB1.i PB1.S
sym_walk wCB1 := run code jt [XK.i, XR.i] CB1.i CB1.S
sym_walk wPB2 := run code jt [CB.i] PB2.i PB2.S
sym_walk wOB := run code jt [CB.i] OB.i OB.S
sym_walk wCB := run code jt [XK.i, XR.i, GB0.i] CB.i CB.S
sym_walk wGB0 := run code jt [GB.i] GB0.i GB0.S
sym_walk wGB := run code jt [XK.i, XR.i] GB.i GB.S

@[expose] public section

/-- A call's ranges in the cut's regions: the segment, which a call on it may write whole. -/
def climS : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- A call's ranges at a cell's cut: the segment and the cell, which `grow_one` may move. -/
def climC : List (Nat × Nat × Nat) := [(1, 0, 272), (2, 0, cellN)]

/-- A call's own write: its return slot. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- `observe(ab)`'s call's own writes: its return slot, `a`'s code at `64(%rsp)`. -/
def limRJ : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 76)]

/-- The page table's slot, the page table loaded: `σ` of the edges to a slot's cut. -/
def σslot (x : Nat) : List (Nat × Sym) :=
  [(70, .load 1 72 8), (60, slotS (.load 1 72 8) x)]

/-- The page's pointer and the cell: `σ` of the edges to an own cell's cut. -/
def σcell (v : Nat) : List (Nat × Sym) := [(71, .load 2 0 8), (63, cellA v)]

/-- An event's push: the length and, for `a`, its state. -/
def σlenA : List (Nat × Sym) := [(66, .load 1 16 8), (68, stS 2)]

/-- The event's slot: the events' pointer, `ptr + 32 len`. -/
def σev : List (Nat × Sym) := [(69, .load 1 8 8), (61, .bin .add .W64 (.load 1 8 8) (shl5 66))]

end

public section

/-! ## `observe(aa)` -/

theorem ok_E1_PA1 : edgeOk2 (σslot 12) E1 PA1 2 wE1.S1 E1.dirty = true ∧
    dirtyFS.all (covered (σslot 12) [] E1 PA1) = true := by decide +kernel
theorem ok_PA1_CA1 : edgeOk2 (σcell 56) PA1 CA1 2 wPA1.S0 PA1.dirty = true ∧
    dirtyFS.all (covered (σcell 56) [] PA1 CA1) = true := by decide +kernel
theorem ok_CA1_J0 : edgeOk2 [(64, .bin .merge .W8 (stS 2) (.lit 1))] CA1 J 2 wCA1.S0 CA1.dirty = true ∧
    dirtyFS.all (covered [(64, .bin .merge .W8 (stS 2) (.lit 1))] [] CA1 J) = true := by
  decide +kernel
theorem ok_CA1_J1 : edgeOk2 [(64, stS 2)] CA1 J 2 wCA1.S1 CA1.dirty = true ∧
    dirtyFS.all (covered [(64, stS 2)] [] CA1 J) = true := by decide +kernel
theorem ok_E2_PA2 : edgeOk2 ((65, blS 12 (.reg .rax)) :: σslot 12) E2 PA2 2 wE2.S1 E2.dirty = true ∧
    dirtyFS.all (covered ((65, blS 12 (.reg .rax)) :: σslot 12) [] E2 PA2) = true := by
  decide +kernel
theorem ok_E2_OA : callOk2 [(65, blS 12 (.reg .rax))] [(.rax, 63)] [] E2 OA 2 wE2.S2 limR climS [] = true ∧
    (dirtyFS ++ limR ++ climS).all (covered [(65, blS 12 (.reg .rax))] (exOf [(.rax, 63)] []) E2 OA) = true ∧
    wE2.S2.reg .rsp = some (.ptr 0 0) ∧ wE2.S2.reg .rdi = some (.ptr 1 0) ∧
    wE2.S2.reg .rsi = some (.un .trunc .W32 (.var 12)) := by decide +kernel
theorem ok_PA2_CA : edgeOk2 [(63, cellA 56)] PA2 CA 2 wPA2.S0 PA2.dirty = true ∧
    dirtyFS.all (covered [(63, cellA 56)] [] PA2 CA) = true := by decide +kernel
theorem ok_OA_CA : edgeOk2 [] OA CA 3 wOA.S0 OA.dirty = true ∧
    dirtyFS.all (covered [] [] OA CA) = true := by decide +kernel
theorem ok_CA_J0 : edgeOk2 [(64, .lit 0)] CA J 2 wCA.S0 CA.dirty = true ∧
    dirtyFS.all (covered [(64, .lit 0)] [] CA J) = true := by decide +kernel
theorem ok_CA_GA0 : edgeOk2 σlenA CA GA0 2 wCA.S1 CA.dirty = true ∧
    dirtyFS.all (covered σlenA [] CA GA0) = true := by decide +kernel
theorem ok_CA_GA0c : callOk2 σlenA [] [] CA GA0 2 wCA.S2 limR climC [] = true ∧
    (dirtyFS ++ limR ++ climS).all (covered σlenA [] CA GA0) = true ∧
    wCA.S2.reg .rsp = some (.ptr 0 0) ∧ wCA.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel
theorem ok_CA_J3 : edgeOk2 [(64, .bin .merge .W8 (.ptr 2 0) (.lit 2))] CA J 2 wCA.S3 CA.dirty = true ∧
    dirtyFS.all (covered [(64, .bin .merge .W8 (.ptr 2 0) (.lit 2))] [] CA J) = true := by
  decide +kernel
theorem ok_CA_J4 : edgeOk2 [(64, .bin .merge .W8 (.bin .merge .W8 (.ptr 2 0) (.lit 2)) (.lit 1))] CA J 2
      wCA.S4 CA.dirty = true ∧
    dirtyFS.all (covered [(64, .bin .merge .W8 (.bin .merge .W8 (.ptr 2 0) (.lit 2)) (.lit 1))] [] CA J)
      = true := by decide +kernel
theorem ok_CA_GA5 : edgeOk2 σlenA CA GA0 2 wCA.S5 CA.dirty = true ∧
    dirtyFS.all (covered σlenA [] CA GA0) = true := by decide +kernel
theorem ok_CA_GA6 : callOk2 σlenA [] [] CA GA0 2 wCA.S6 limR climC [] = true ∧
    (dirtyFS ++ limR ++ climS).all (covered σlenA [] CA GA0) = true ∧
    wCA.S6.reg .rsp = some (.ptr 0 0) ∧ wCA.S6.reg .rdi = some (.ptr 1 0) := by decide +kernel
theorem ok_CA_J7 : edgeOk2 [(64, .bin .merge .W8 (.bin .merge .W8 (.ptr 2 0) (.lit 2)) (.lit 1))] CA J 2
      wCA.S7 CA.dirty = true ∧
    dirtyFS.all (covered [(64, .bin .merge .W8 (.bin .merge .W8 (.ptr 2 0) (.lit 2)) (.lit 1))] [] CA J)
      = true := by decide +kernel
theorem ok_GA0_GA : edgeOk2 σev GA0 GA 2 wGA0.S0 GA0.dirty = true ∧
    dirtyFS.all (covered σev [] GA0 GA) = true := by decide +kernel
theorem ok_GA_J : edgeOk2 [(64, .un .trunc .W32 (.var 68))] GA J 2 wGA.S0 GA.dirty = true ∧
    dirtyFS.all (covered [(64, .un .trunc .W32 (.var 68))] [] GA J) = true := by decide +kernel

/-! ## `observe(ab)` -/

theorem ok_J_PB2 : edgeOk2 ((65, blS 7 (.var 64)) :: σslot 7) J PB2 2 wJ.S1 J.dirty = true ∧
    dirtyFS.all (covered ((65, blS 7 (.var 64)) :: σslot 7) [] J PB2) = true := by decide +kernel
theorem ok_J_OB : callOk2 [(65, blS 7 (.var 64))] [(.rax, 63)] [] J OB 2 wJ.S2 limRJ climS [] = true ∧
    (dirtyFS ++ limR ++ climS).all (covered [(65, blS 7 (.var 64))] (exOf [(.rax, 63)] []) J OB) = true ∧
    wJ.S2.reg .rsp = some (.ptr 0 0) ∧ wJ.S2.reg .rdi = some (.ptr 1 0) ∧
    wJ.S2.reg .rsi = some (.un .trunc .W32 (.var 7)) := by decide +kernel
theorem ok_J_PB1 : edgeOk2 (σslot 7) J PB1 2 wJ.S4 J.dirty = true ∧
    dirtyFS.all (covered (σslot 7) [] J PB1) = true := by decide +kernel
theorem ok_PB1_CB1 : edgeOk2 (σcell 57) PB1 CB1 2 wPB1.S0 PB1.dirty = true ∧
    dirtyFS.all (covered (σcell 57) [] PB1 CB1) = true := by decide +kernel
theorem ok_CB1_XK0 : edgeOk2 [] CB1 XK 2 wCB1.S0 CB1.dirty = true ∧
    dirtyFS.all (covered [] [] CB1 XK) = true := by decide +kernel
theorem ok_CB1_XR0 : edgeOk2 [] CB1 XR 2 wCB1.S0 CB1.dirty = true ∧
    dirtyFS.all (covered [] [] CB1 XR) = true := by decide +kernel
theorem ok_CB1_XK1 : edgeOk2 [] CB1 XK 2 wCB1.S1 CB1.dirty = true ∧
    dirtyFS.all (covered [] [] CB1 XK) = true := by decide +kernel
theorem ok_CB1_XR1 : edgeOk2 [] CB1 XR 2 wCB1.S1 CB1.dirty = true ∧
    dirtyFS.all (covered [] [] CB1 XR) = true := by decide +kernel
theorem ok_PB2_CB : edgeOk2 [(63, cellA 57)] PB2 CB 2 wPB2.S0 PB2.dirty = true ∧
    dirtyFS.all (covered [(63, cellA 57)] [] PB2 CB) = true := by decide +kernel
theorem ok_OB_CB : edgeOk2 [] OB CB 3 wOB.S0 OB.dirty = true ∧
    dirtyFS.all (covered [] [] OB CB) = true := by decide +kernel
theorem ok_CB_XK0 : edgeOk2 [] CB XK 2 wCB.S0 CB.dirty = true ∧
    dirtyFS.all (covered [] [] CB XK) = true := by decide +kernel
theorem ok_CB_XR0 : edgeOk2 [] CB XR 2 wCB.S0 CB.dirty = true ∧
    dirtyFS.all (covered [] [] CB XR) = true := by decide +kernel
theorem ok_CB_GB0 : edgeOk2 [(66, .load 1 16 8)] CB GB0 2 wCB.S1 CB.dirty = true ∧
    dirtyFS.all (covered [(66, .load 1 16 8)] [] CB GB0) = true := by decide +kernel
theorem ok_CB_GB0c : callOk2 [(66, .load 1 16 8)] [] [] CB GB0 2 wCB.S2 limR climC [] = true ∧
    (dirtyFS ++ limR ++ climS).all (covered [(66, .load 1 16 8)] [] CB GB0) = true ∧
    wCB.S2.reg .rsp = some (.ptr 0 0) ∧ wCB.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel
theorem ok_CB_XK3 : edgeOk2 [] CB XK 2 wCB.S3 CB.dirty = true ∧
    dirtyFS.all (covered [] [] CB XK) = true := by decide +kernel
theorem ok_CB_XR3 : edgeOk2 [] CB XR 2 wCB.S3 CB.dirty = true ∧
    dirtyFS.all (covered [] [] CB XR) = true := by decide +kernel
theorem ok_GB0_GB : edgeOk2 σev GB0 GB 2 wGB0.S0 GB0.dirty = true ∧
    dirtyFS.all (covered σev [] GB0 GB) = true := by decide +kernel
theorem ok_GB_XK : edgeOk2 [] GB XK 2 wGB.S0 GB.dirty = true ∧
    dirtyFS.all (covered [] [] GB XK) = true := by decide +kernel
theorem ok_GB_XR : edgeOk2 [] GB XR 2 wGB.S0 GB.dirty = true ∧
    dirtyFS.all (covered [] [] GB XR) = true := by decide +kernel

/-! ## The cuts' common facts -/

theorem E1_ok : CutOk E1 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem E2_ok : CutOk E2 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem PA1_ok : CutOk PA1 slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CA1_ok : CutOk CA1 cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem PA2_ok : CutOk PA2 slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem OA_ok : CutOk OA cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CA_ok : CutOk CA cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem GA0_ok : CutOk GA0 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem GA_ok : CutOk GA [(61, 8)] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem J_ok : CutOk J [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem PB1_ok : CutOk PB1 slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CB1_ok : CutOk CB1 cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem PB2_ok : CutOk PB2 slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem OB_ok : CutOk OB cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem CB_ok : CutOk CB cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem GB0_ok : CutOk GB0 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem GB_ok : CutOk GB [(61, 8)] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem XK_ok : CutOk XK [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem XR_ok : CutOk XR [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩

/-! ## The leaves' writes -/

/-- The abandoned flag's write (`movb $1, 264(sa)`). -/
@[expose] def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- An event's push: the length (`16(sa)`), the event's tag and cell (region 2's 8 bytes). -/
@[expose] def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 8)]

/-- `a`'s code at `64(%rsp)`. -/
@[expose] def limJ : List (Nat × Nat × Nat) := [(0, 72, 76)]

/-- The leaves that write nothing. -/
theorem wr_none : writesWithin wE1.S0 [] = true ∧ writesWithin wE1.S1 [] = true ∧
    writesWithin wPA1.S0 [] = true ∧ writesWithin wCA1.S1 [] = true ∧
    writesWithin wE2.S0 [] = true ∧ writesWithin wE2.S1 [] = true ∧
    writesWithin wPA2.S0 [] = true ∧ writesWithin wOA.S0 [] = true ∧
    writesWithin wCA.S0 [] = true ∧ writesWithin wCA.S1 [] = true ∧
    writesWithin wCA.S3 [] = true ∧ writesWithin wCA.S5 [] = true ∧
    writesWithin wGA0.S0 [] = true ∧
    writesWithin wPB1.S0 [] = true ∧ writesWithin wCB1.S1 [] = true ∧
    writesWithin wPB2.S0 [] = true ∧ writesWithin wOB.S0 [] = true ∧
    writesWithin wCB.S0 [] = true ∧ writesWithin wCB.S1 [] = true ∧
    writesWithin wGB0.S0 [] = true := by decide +kernel

/-- The leaves that set the abandoned flag. -/
theorem wr_ab : (writesWithin wCA1.S0 limAb = true ∧ findWrite 1 264 wCA1.S0.mem = some (.lit 1, 0)) ∧
    (writesWithin wCA.S4 limAb = true ∧ findWrite 1 264 wCA.S4.mem = some (.lit 1, 0)) ∧
    (writesWithin wCA.S7 limAb = true ∧ findWrite 1 264 wCA.S7.mem = some (.lit 1, 0)) ∧
    (writesWithin wCB1.S0 limAb = true ∧ findWrite 1 264 wCB1.S0.mem = some (.lit 1, 0)) ∧
    (writesWithin wCB.S3 limAb = true ∧ findWrite 1 264 wCB.S3.mem = some (.lit 1, 0)) := by
  decide +kernel

/-- The events' pushes: the length plus one, the tag `2`, the cell. -/
theorem wr_ev : writesWithin wGA.S0 limEv = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wGA.S0.mem = some (.bin .add .W64 (.var 66) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 i wGA.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wGA.S0.mem = some (.un .trunc .W32 (.var 12), i)) ∧
    writesWithin wGB.S0 limEv = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wGB.S0.mem = some (.bin .add .W64 (.var 66) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 i wGB.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wGB.S0.mem = some (.un .trunc .W32 (.var 7), i)) := by
  decide +kernel

/-- The panics' RSP. -/
theorem panic_rsp : wE1.S0.reg .rsp = some (.ptr 0 8) ∧ wE2.S0.reg .rsp = some (.ptr 0 8) ∧
    wJ.S0.reg .rsp = some (.ptr 0 8) ∧ wJ.S3.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- `J`'s leaves write `a`'s code at `64(%rsp)`. -/
theorem wr_J : writesWithin wJ.S0 limJ = true ∧ writesWithin wJ.S1 limJ = true ∧
    writesWithin wJ.S3 limJ = true ∧ writesWithin wJ.S4 limJ = true := by decide +kernel

/-! ## The call leaves' registers -/

/-- The call leaves keep R12, RBP (the cells) and R15. -/
theorem call_keep : (∀ S ∈ [wE2.S2, wCA.S2, wCA.S6, wJ.S2, wCB.S2],
    S.reg .r12 = some (.var 12) ∧ S.reg .rbp = some (.var 7) ∧ S.reg .r15 = some (.var 15)) := by
  decide +kernel

/-- A leaf's RSP, the frame's `8`. -/
theorem leaf_rsp8 : ∀ S ∈ [wE1.S0, wE2.S0, wE2.S1, wCA.S0, wCA.S1, wCA.S3, wCA.S5, wGA0.S0,
    wJ.S0, wJ.S3, wCB.S0, wCB.S1, wGB0.S0], S.reg .rsp = some (.ptr 0 8) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
