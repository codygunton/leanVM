module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cuts

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(c)`'s walks

One `sym_walk` per cut (`ObsC.Cuts`), and each edge's check (`decide +kernel`). The leaves:

- `wC0`: the second own range's panic (`S0`), its slot (`S1`), `over` (`S2`), the first own
  range's panic (`S3`), its slot (`S4`);
- `wK1`: abandoned (`S0`), unwritten (`S1`), written to 6287 (`S2`, `S4`) or 6275 (`S3`);
- `wK1`'s 6287 and 6275 leaves share `S2`; `wK2`, `wKO`: their states in the order `ok_K2`,
  `ok_KO` list them (the states of leaves that differ only in their conditions shared).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wC0 := run code jt [P1.i, P2.i, panicI] C0.i C0.S
sym_walk wP1 := run code jt [K1.i] P1.i P1.S
sym_walk wK1 := run code jt [XR.i, X1.i, X2.i] K1.i K1.S
sym_walk wP2 := run code jt [K2.i] P2.i P2.S
sym_walk wK2 := run code jt [XR.i, X1.i, X2.i, G0.i] K2.i K2.S
sym_walk wKO := run code jt [XR.i, X1.i, X2.i, G0.i] KO.i KO.S
sym_walk wG0 := run code jt [G.i] G0.i G0.S
sym_walk wG := run code jt [XR.i] G.i G.S

@[expose] public section

/-- A call's ranges in the cut's regions: the segment, which a call on it may write whole. -/
def climS : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- A call's ranges in a cell's cut: the segment, the cell (`ObsAB.climC`). -/
def climC : List (Nat × Nat × Nat) := [(1, 0, 272), (2, 0, cellN)]

/-- The event's push's writes: the length, the slot's first 8 bytes (`ObsAB.limEv`). -/
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 8)]

/-- A call's own write: its return slot. -/
def limR : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The first own range's bounds, the page table and its slot: `σ` of the edge to `P1`. -/
def σP1 : List (Nat × Sym) :=
  [(40, .load 1 224 4), (41, .load 1 228 4), (70, .load 1 72 8), (60, slotS (.load 1 72 8) 58)]

/-- BL: `σ` of the edges past the second own range's test. -/
def σbl : List (Nat × Sym) := [(65, blS 58 (.load 1 224 4))]

/-- BL, the page table and its slot: `σ` of the edge to `P2`. -/
def σP2 : List (Nat × Sym) := σbl ++ [(70, .load 1 72 8), (60, slotS (.load 1 72 8) 58)]

/-- The page's pointer and the cell: `σ` of the edge to `K1`. -/
def σK1 : List (Nat × Sym) := [(71, .load 2 0 8), (63, cellA 58)]

/-- An event's push: the length. -/
def σlen : List (Nat × Sym) := [(66, .load 1 16 8)]

/-- The event's slot: the events' pointer, `ptr + 32 len`. -/
def σev : List (Nat × Sym) := [(69, .load 1 8 8), (61, .bin .add .W64 (.load 1 8 8) (shl5 66))]

/-- An edge from a cell's cut `A` to an exit `B` with `σ`, the leaf `S`. -/
def exitOk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 σ A B 2 S A.dirty && dirtyFS.all (covered σ [] A B)

/-- A call of `grow_one<Event>` from the cell's cut `A` to `G0`, the leaf `S`. -/
def growOk (A : Cut2) (S : SState) : Bool :=
  callOk2 σlen [] [] A G0 2 S limR climS [] && writesWithin S limR &&
    (dirtyFS ++ limR ++ climS).all (covered σlen [] A G0) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 1 0)

end

public section

/-! ## From `C0` -/

theorem ok_C0_P1 : edgeOk2 σP1 C0 P1 2 wC0.S4 C0.dirty = true ∧
    dirtyFS.all (covered σP1 [] C0 P1) = true := by decide +kernel
theorem ok_C0_P2 : edgeOk2 σP2 C0 P2 2 wC0.S1 C0.dirty = true ∧
    dirtyFS.all (covered σP2 [] C0 P2) = true := by decide +kernel
theorem ok_C0_KO : callOk2 σbl [(.rax, 63)] [] C0 KO 2 wC0.S2 limR climS [] = true ∧
    writesWithin wC0.S2 limR = true ∧
    (dirtyFS ++ limR ++ climS).all (covered σbl (exOf [(.rax, 63)] []) C0 KO) = true ∧
    wC0.S2.reg .rsp = some (.ptr 0 0) ∧ wC0.S2.reg .rdi = some (.ptr 1 0) ∧
    wC0.S2.reg .rsi = some (.var 58) := by decide +kernel

/-- The panics' leaves: RSP `R`. -/
theorem ok_C0_panic : wC0.S0.reg .rsp = some (.ptr 0 8) ∧ wC0.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-! ## The first own range -/

theorem ok_P1_K1 : edgeOk2 σK1 P1 K1 2 wP1.S0 P1.dirty = true ∧
    dirtyFS.all (covered σK1 [] P1 K1) = true := by decide +kernel
theorem ok_K1 : exitOk [] K1 XR wK1.S0 = true ∧ exitOk [] K1 XR wK1.S1 = true ∧
    exitOk [] K1 X2 wK1.S2 = true ∧ exitOk [] K1 X1 wK1.S2 = true ∧
    exitOk [] K1 X2 wK1.S3 = true := by decide +kernel

/-! ## The second own range, `over` -/

theorem ok_P2_K2 : edgeOk2 [(63, cellA 58)] P2 K2 2 wP2.S0 P2.dirty = true ∧
    dirtyFS.all (covered [(63, cellA 58)] [] P2 K2) = true := by decide +kernel
theorem ok_K2 : exitOk [] K2 X2 wK2.S0 = true ∧ exitOk [] K2 X2 wK2.S1 = true ∧
    exitOk [] K2 X1 wK2.S1 = true ∧ exitOk [] K2 XR wK2.S2 = true ∧
    exitOk σlen K2 G0 wK2.S3 = true ∧ growOk K2 wK2.S4 = true ∧
    exitOk [] K2 XR wK2.S5 = true ∧ exitOk [] K2 XR wK2.S6 = true ∧
    exitOk σlen K2 G0 wK2.S7 = true ∧ growOk K2 wK2.S8 = true := by decide +kernel
theorem ok_KO : exitOk [] KO XR wKO.S0 = true ∧ exitOk σlen KO G0 wKO.S1 = true ∧
    growOk KO wKO.S2 = true ∧ exitOk [] KO X2 wKO.S3 = true ∧
    exitOk [] KO X2 wKO.S4 = true ∧ exitOk [] KO X1 wKO.S4 = true ∧
    exitOk [] KO XR wKO.S5 = true ∧ exitOk σlen KO G0 wKO.S6 = true ∧
    growOk KO wKO.S7 = true ∧ exitOk [] KO XR wKO.S8 = true := by decide +kernel

/-! ## The event's push -/

theorem ok_G0_G : edgeOk2 σev G0 G 2 wG0.S0 G0.dirty = true ∧
    dirtyFS.all (covered σev [] G0 G) = true := by decide +kernel
theorem ok_G_XR : exitOk [] G XR wG.S0 = true := by decide +kernel

/-! ## The cuts' common facts and the leaves' writes -/

theorem C0_ok : ObsAB.CutOk C0 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem P1_ok : ObsAB.CutOk P1 slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem K1_ok : ObsAB.CutOk K1 cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem XR_ok : ObsAB.CutOk XR [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem X1_ok : ObsAB.CutOk X1 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem X2_ok : ObsAB.CutOk X2 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩

theorem P2_ok : ObsAB.CutOk P2 slotR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem KO_ok : ObsAB.CutOk KO cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩

/-- `over(c)`'s call leaf keeps R12, RBP and R15. -/
theorem ok_C0_KO_regs : wC0.S2.reg .r12 = some (.var 12) ∧ wC0.S2.reg .rbp = some (.var 7) ∧
    wC0.S2.reg .r15 = some (.var 15) := by
  decide +kernel

/-- The leaves to `P2`, `P1` and `K1` write nothing. -/
theorem wr_C0 : writesWithin wC0.S1 [] = true ∧ writesWithin wC0.S4 [] = true ∧
    writesWithin wP1.S0 [] = true := by decide +kernel

/-- The exits' R10: the segment. -/
theorem exits_r10 : XR.S.reg .r10 = some (.ptr 1 0) ∧ X1.S.reg .r10 = some (.ptr 1 0) ∧
    X2.S.reg .r10 = some (.ptr 1 0) := by decide +kernel

/-- `K1`'s leaves' writes: the abandoned flag (`S0`), nothing (the others). -/
theorem wr_K1 : (writesWithin wK1.S0 [(1, 264, 265)] = true ∧
      findWrite 1 264 wK1.S0.mem = some (.lit 1, 0)) ∧
    writesWithin wK1.S1 [] = true ∧ writesWithin wK1.S2 [] = true ∧
    writesWithin wK1.S3 [] = true := by decide +kernel

/-! ## The second own range, `over`, the event: facts for `ObsC.Second` -/

theorem K2_ok : ObsAB.CutOk K2 cellR :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem G0_ok : ObsAB.CutOk G0 [] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩
theorem G_ok : ObsAB.CutOk G [(61, 8)] :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ h ↦ by cases h⟩

/-- The leaves that write nothing. -/
theorem wr_none2 : writesWithin wK2.S0 [] = true ∧ writesWithin wK2.S1 [] = true ∧
    writesWithin wK2.S6 [] = true ∧ writesWithin wKO.S1 [] = true ∧
    writesWithin wKO.S3 [] = true ∧ writesWithin wKO.S4 [] = true ∧
    writesWithin wKO.S6 [] = true ∧ writesWithin wG0.S0 [] = true ∧
    writesWithin wP2.S0 [] = true := by decide +kernel

/-- The leaves that give up: the abandoned flag. -/
theorem wr_flag2 : (writesWithin wK2.S2 [(1, 264, 265)] = true ∧
      findWrite 1 264 wK2.S2.mem = some (.lit 1, 0)) ∧
    (writesWithin wKO.S8 [(1, 264, 265)] = true ∧
      findWrite 1 264 wKO.S8.mem = some (.lit 1, 0)) := by decide +kernel

/-- `grow_one<Event>`'s calls from `KO`, over the cell's region too (`climC`), and the
call leaves' registers. -/
theorem ok_KO_grow : callOk2 σlen [] [] KO G0 2 wKO.S2 limR climC [] = true ∧
    callOk2 σlen [] [] KO G0 2 wKO.S7 limR climC [] = true ∧
    wKO.S2.reg .rsp = some (.ptr 0 0) ∧ wKO.S2.reg .r12 = some (.var 12) ∧
    wKO.S2.reg .rbp = some (.var 7) ∧ wKO.S2.reg .rdi = some (.ptr 1 0) ∧
    wKO.S7.reg .rsp = some (.ptr 0 0) ∧ wKO.S7.reg .r12 = some (.var 12) ∧
    wKO.S7.reg .rbp = some (.var 7) ∧ wKO.S7.reg .rdi = some (.ptr 1 0) := by decide +kernel

/-- `grow_one<Event>`'s call leaves keep R15. -/
theorem ok_KO_grow15 : wKO.S2.reg .r15 = some (.var 15) ∧ wKO.S7.reg .r15 = some (.var 15) := by
  decide +kernel

/-- The event's push: the length plus one, the tag `2`, `ac`'s low `u32`. -/
theorem wr_G : writesWithin wG.S0 limEv = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wG.S0.mem = some (.bin .add .W64 (.var 66) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 i wG.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wG.S0.mem = some (.un .trunc .W32 (.var 58), i)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC
