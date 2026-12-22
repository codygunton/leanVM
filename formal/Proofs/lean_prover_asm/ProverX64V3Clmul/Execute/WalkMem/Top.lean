module

public import ProverX64V3Clmul.Execute.WalkMem.Kit
public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.GrowRun
public import ProverX64V3Clmul.Execute.WalkMem.Run
public import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s hint loop's body (x86-64)

`.LBB484_27` (directive 249): the `i`th hint of the pc's list, at `hp + 40 i`, and its stream's
index, at `sp + 4 i`; the index to its slot (`448`), the hint to `96`, the hint's name for
`m.hint` into the `Mem` (`744`, from the two lookup tables `.Lswitch.table…`), then the jump
through `.LJTI484_0` by the hint's tag. `top_step`: from `TopSt`, the hint's handler's entry in
`HintPre` (`Pieces.top`).

The walk's extra regions (`topEx`): `5` the hint (40 bytes), `6` its stream's index (4), `7` and
`8` the names' tables, `9` the jump table; all read-only. The tag (the hint's first `u32`) is
below 16 (`topBd`), which bounds the tables' indexed loads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (maxSteps)

@[expose] public section

/-- `5 i` as the code forms it. -/
def topI5 : Sym := .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))

/-- The hint's address: the hints' pointer (slot `744`) plus `40 i`. -/
def topHintA : Sym := .bin .add .W64 (.load 0 752 8) (.bin .mul .W64 topI5 (.lit 8))

/-- The stream's index's address: the indices' pointer (slot `968`) plus `4 i`. -/
def topSidA : Sym := .bin .add .W64 (.load 0 976 8) (.bin .mul .W64 (.reg .rdx) (.lit 4))

/-- The extra regions' sizes. -/
def topSizes : List Nat := [40, 4, 16, 64, 64]

/-- The read-only regions. -/
def topRo : List Nat := [5, 6, 7, 8, 9]

/-- The label regions. -/
def topLabs : List (Label × Nat) := [(hintNamesLabel, 7), (hintNamesRelLabel, 8), (jtLabel 0, 9)]

/-- The tag's bound. -/
def topBd : List (Sym × Nat) := [(.load 5 0 4, 16)]

/-- The walk's state at the body. -/
def topS : SState :=
  handlerS topSizes topRo [(.rbp, .ptr 2 0)] [] [(topHintA, 5, 0), (topSidA, 6, 0)] topLabs topBd

end

set_option Elab.async false

sym_walk wTop := run ExecuteMem.code jt [] 249 topS

/-- The jump's target: the jump table's base plus its entry at the tag. -/
def topJmp : Sym :=
  .bin .add .W64 (.label (jtLabel 0)) (.un (.sext .W32) .W64 (.loadx 9 0 (.bin .mul .W64 (.load 5 0 4) (.lit 4)) 4))

public section

/-- The hint's name's length, from the lengths' table by the tag. -/
def topNameLen : Sym := .un (.zext .W8) .W32 (.loadx 7 0 (.load 5 0 4) 1)

/-- The hint's name's pointer, from the offsets' table by the tag. -/
def topNamePtr : Sym :=
  .bin .add .W64 (.label hintNamesRelLabel)
    (.un (.sext .W32) .W64 (.loadx 8 0 (.bin .mul .W64 (.load 5 0 4) (.lit 4)) 4))

/-- **The body's leaf**: the jump by the tag; the writes (the hint to `96`, the name to the
`Mem`'s `744`, the index to `448`); R14 the hint, EBX its stream, EAX its tag, RBP the `Mem`. -/
theorem top_leaf : wTop.S0.mem = [⟨0, 104, 8, topHintA⟩, ⟨2, 752, 8, topNameLen⟩,
      ⟨2, 744, 8, topNamePtr⟩, ⟨0, 456, 8, .reg .rdx⟩] ∧
    wTop.S0.reg .r14 = some topHintA ∧ wTop.S0.reg .rbx = some (.load 6 0 4) ∧
    wTop.S0.reg .rax = some (.load 5 0 4) ∧ wTop.S0.reg .rbp = some (.ptr 2 0) ∧
    wTop.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-! ## Arithmetic -/

/-- `(i + 4 i) · 8 = 40 i`, as the code forms the hint's offset. -/
theorem i5_mul8 (i : Nat) :
    (BitVec.ofNat 64 i + BitVec.ofNat 64 i * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (40 * i) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  ring

/-- `i · 4` as `BitVec.ofNat`. -/
theorem mul4 (i : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * i) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- The stream's index's address: `streams + 4 first + 4 i`. -/
theorem sid_addr (b : BitVec 64) (f i : Nat) :
    b + BitVec.ofNat 64 (4 * f) + BitVec.ofNat 64 (4 * i) = b + BitVec.ofNat 64 (4 * (f + i)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- **Two ranges that share no byte are apart**, neither wrapping. -/
theorem apart_of_forall {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ j < n, ¬ InRange b k (a + BitVec.ofNat 64 j)) : Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have hj := h (b.toNat - a.toNat) (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · have hj := h 0 (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega

end

/-! ## The environment -/

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- The body's extra regions: the hint, its stream's index, the names' tables, the jump table. -/
def topEx (hp sp : BitVec 64) (i : Nat) : List Region :=
  [(hp + BitVec.ofNat 64 (40 * i), 40), (sp + BitVec.ofNat 64 (4 * i), 4),
    (addrOf hintNamesLabel, 16), (addrOf hintNamesRelLabel, 64), (addrOf (jtLabel 0), 64)]

theorem topEx_sizes (hp sp : BitVec 64) (i : Nat) : (topEx hp sp i).map (·.2) = topSizes := rfl

/-- An extra region's base. -/
theorem topEx_base (m : MachineData) {hp sp : BitVec 64} {i j : Nat} {r : Region}
    (h : (topEx hp sp i)[j]? = some r) :
    (c.env m (topEx hp sp i) topRo 0).base (5 + j) = r.1 := by
  refine Env.base_eq (n := r.2) ?_
  change (c.fixedRegs ++ topEx hp sp i)[5 + j]? = some (r.1, r.2)
  rw [List.getElem?_append_right (by simp [Ctx.fixedRegs]),
    show 5 + j - c.fixedRegs.length = j by simp [Ctx.fixedRegs], h]

/-- A load from a region whose bytes hold a word. -/
theorem load_of_wordAt {env : Env} {r o n v : Nat} {b : BitVec 64}
    (hb : env.base r = b) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    env.load r o n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

omit [Host] in
/-- A word of `n` bytes is below `256 ^ n`. -/
theorem lt_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n := by
  rw [← h.2]; exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _

/-- **What the hint loop's spills keep**: the loop's state, where memory changed only in the
frame's slots `96` and `448` and the `Mem`'s hint name. (`On.of_spills`'s instance.) -/
def TopSpills (c : Ctx) (L : Nat) : Prop :=
  ∀ (s : LS) (m m' : MachineData), On c s L m → rspOf m' = c.R → m'.df = false →
    Kept m.dmem m'.dmem → SameOutside m.dmem m'.dmem (fun p ↦ InRange (c.slot 96) 8 p ∨
      InRange (c.slot 448) 8 p ∨ InRange c.hintName.1 c.hintName.2 p) → On c s L m'

end

/-! ## The body -/

public section

variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **The hint loop's body**: from `TopSt`, the hint's handler's entry (`Pieces.top`), given the
spills' frame law. -/
theorem top_step (hpl : Placed ExecuteMem.code k) (hsp : TopSpills c L) {s0 : LS} {i : Nat}
    {st : MachineState} (h : TopSt k c a L s0 i st) :
    Eventually (step1 Host.exe) (fun st ↦ HintSt k c a L s0 i st ∨ AtStop st) st := by
  obtain ⟨hpc, s, l, hp, sp, hi, pass, hl, hup, same, ptrs, hon, hit, w1016, w744, w968, hrdx,
    hrbp, acc⟩ := h
  -- The plan's facts at the pc, and the hint's.
  have hsh := hon.held.shared
  have hPA := c.K.shared_plan _ _ _ _ _ hsh
  obtain ⟨-, hat⟩ := hPA.atEntry s0.r.pc pass.pcLt
  rw [hl] at hat
  obtain ⟨-, -, hLA⟩ := hat
  obtain ⟨-, hhp, hsp⟩ := ptrs
  have hLA' := hLA
  rw [← hhp] at hLA'
  obtain ⟨htag, -, hmap, hsid⟩ := hLA'.hint i hi
  obtain ⟨hnwH, hrdH⟩ := c.K.shared_hints _ _ _ _ _ hsh s0.r.pc l hl i hi
  obtain ⟨hnwS, hrdS⟩ := c.K.shared_sids _ _ _ _ _ hsh s0.r.pc l hl i hi
  rw [← hhp] at hnwH hrdH
  have hspi : sp + BitVec.ofNat 64 (4 * i) =
      c.ph.streams + BitVec.ofNat 64 (4 * (c.ph.lfirst (c.ph.atv s0.r.pc - 1) + i)) := by
    rw [hsp, sid_addr]
  rw [← hspi] at hnwS hrdS hsid
  sorry

end

end ProverX64V3Clmul.Execute.WalkMem
