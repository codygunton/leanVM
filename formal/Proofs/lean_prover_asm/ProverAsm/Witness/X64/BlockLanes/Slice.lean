module

public import ProverAsm.Witness.X64.BlockLanes.Pieces
public import ProverAsm.Witness.X64.BlockLanes.Cuts
public import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Lanes.Stage
public import ProverAsm.Witness.X64.Tramp.Round.Iota
public import ProverAsm.Witness.X64.Tramp.Round.Words
public import ProverAsm.Witness.X64.Tramp.Glue
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Frame
public meta import ProverAsm.Witness.X64.BlockLanes.Cuts
public meta import ProverAsm.Witness.X64.BlockLanes.Pieces
public meta import ProverAsm.Witness.X64.Transpose.Stage
public meta import ProverAsm.Witness.X64.Lanes.Stage
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
public import ProverAsm.Runtime.X64.CallRule

/-!
# `block_lanes_into`'s first loop on no inputs: `BlSliceSpec`

`block_lanes_into` runs its block's first loop on no inputs: `25 · 8` transposes of zero rows, each
storing its 64 words into the state. The rows and the masks known, the executor folds every value:
each of the 200 iterations (`sw80`, from directive `80`) writes zeros into the state, and the frame
from offset `128`. The loop's invariant (`SlOk`) keeps the state zero; `bl_slice_spec` runs the
loop from its entry (`sw62`) to its exit (directive `372`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Witness.X64.Tramp
open ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Transpose
open ProverAsm.Witness.X64.Tramp.Round (eval_add_lit eval_cmp_eq apart_of_not_inRange)
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto

@[expose] public section

/-- The slice's constants as tables, with the alignment the `vmovdqa` of `.LCPI207_4` needs. -/
def sTables : List Table :=
  sliceTables.map fun t ↦ (t.1, t.2, if t.1 = ".LCPI207_4" then 32 else 1)

/-- The slice's setting: the frame's 1248 bytes and the constants. -/
def sT : Setting where
  code := code
  frameSize := 1248
  tables := sTables

/-- YMM9: the `vpshufb` mask `.LCPI207_4`. -/
def mask9 : List Sym :=
  [.lit 0x0908010009080100, .lit 0x0b0a03020b0a0302, .lit 0x1d1c15141d1c1514, .lit 0x1f1e17161f1e1716]

/-- The loop's entry (directive `62`): RBX the state (ghost `22`). -/
def t62 : Tpl := sT.tpl [(.rbx, .var 22)] []

/-- An iteration's registers (directive `80`): the frame's pointers, R12 the row's word (region `6`,
at offset `192`), R13 the word `w` (ghost `20`), R11 the lane plus one (ghost `21`). -/
def regs80 : List (Reg64 × Sym) :=
  [(.rax, .ptr 0 448), (.rcx, .ptr 0 320), (.rsi, .ptr 0 256), (.r8, .ptr 0 224), (.r12, .ptr 6 192),
    (.r13, .var 20), (.r11, .var 21)]

/-- An iteration's vector registers: YMM9 the `vpshufb` mask, YMM4 the 16-bit mask. -/
def vregs80 : List (RegMm × List Sym) := [(.mm9, mask9), (.mm4, mask8Lanes)]

/-- **An iteration's template** (directive `80`): the frame, the constants, and the 4040 bytes of
the state the iteration stores into (region `6`, writable). -/
def t80 : Tpl := { sT.tpl regs80 vregs80 [4040] with ro := [1, 2, 3, 4, 5] }

/-- The iteration's writes: the frame from `128`, the state's row. -/
def lim80 : List (Nat × Nat × Nat) := [(0, 128, 1248), (6, 0, 4040)]

/-- Every write into region `r` is zero. -/
def zeroIn (r : Nat) (S : SState) : Bool := S.mem.all fun w ↦ w.r != r || w.v == .lit 0

end

set_option Elab.async false

public section

sym_walk sw62 := run code jt [80] 62 t62.S
sym_walk sw80 := run code jt [80, 372] 80 t80.S

end

theorem chk62 : sw62.S0.reg .rax = some (.ptr 0 448) ∧ sw62.S0.reg .rcx = some (.ptr 0 320) ∧
    sw62.S0.reg .rsi = some (.ptr 0 256) ∧ sw62.S0.reg .r8 = some (.ptr 0 224) ∧
    sw62.S0.reg .r9 = some (.bin .add .W64 (.var 22) (.lit 192)) ∧
    sw62.S0.reg .r11 = some (.lit 1) ∧ sw62.S0.reg .r12 = some (.bin .add .W64 (.var 22) (.lit 192)) ∧
    sw62.S0.reg .r13 = some (.lit 0) ∧ sw62.S0.reg .rsp = some (.ptr 0 0) ∧
    sw62.S0.reg .rbp = some (.reg .rbp) ∧
    sw62.S0.vreg .mm9 = some mask9 ∧ sw62.S0.vreg .mm4 = some mask8Lanes ∧
    writesWithin sw62.S0 [] = true := by decide +kernel

/-- What the three leaves of an iteration share: the frame's pointers, RSP and RBP, the masks, the
writes within the frame from `128` and the row, zeros in the row. -/
def common80 (S : SState) : Bool :=
  S.reg .rax == some (.ptr 0 448) && S.reg .rcx == some (.ptr 0 320) &&
    S.reg .rsi == some (.ptr 0 256) && S.reg .r8 == some (.ptr 0 224) &&
    S.reg .rsp == some (.ptr 0 0) && S.reg .rbp == some (.reg .rbp) &&
    S.vreg .mm9 == some mask9 && S.vreg .mm4 == some mask8Lanes &&
    writesWithin S lim80 && zeroIn 6 S

theorem chk80 : common80 sw80.S0 = true ∧ common80 sw80.S1 = true ∧ common80 sw80.S2 = true ∧
    sw80.S0.reg .r9 = some (.reg .r9) ∧ sw80.S0.reg .r11 = some (.var 21) ∧
    sw80.S0.reg .r12 = some (.ptr 6 200) ∧
    sw80.S0.reg .r13 = some (.bin .add .W64 (.var 20) (.lit 1)) ∧
    sw80.S1.reg .r9 = some (.bin .add .W64 (.lit 4096) (.reg .r9)) ∧
    sw80.S1.reg .r11 = some (.bin .add .W64 (.var 21) (.lit 1)) ∧
    sw80.S1.reg .r12 = some (.bin .add .W64 (.lit 4096) (.reg .r9)) ∧
    sw80.S1.reg .r13 = some (.lit 0) := by decide +kernel

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem common80_iff {S : SState} (h : common80 S = true) :
    S.reg .rax = some (.ptr 0 448) ∧ S.reg .rcx = some (.ptr 0 320) ∧
    S.reg .rsi = some (.ptr 0 256) ∧ S.reg .r8 = some (.ptr 0 224) ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rbp = some (.reg .rbp) ∧
    S.vreg .mm9 = some mask9 ∧ S.vreg .mm4 = some mask8Lanes ∧
    writesWithin S lim80 = true ∧ zeroIn 6 S = true := by
  simp only [common80, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-! ## Facts -/

theorem vecOk_lits {E E' : Env} {ls : List Sym} (hl : ∀ s ∈ ls, ∃ n, s = .lit n) {n : Nat}
    {x : BitVec n} (h : VecOk E ls x) : VecOk E' ls x := fun j hj ↦ by
  rw [h j hj]
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD]
  cases hs : ls[j]? with
  | none => rfl
  | some s =>
    obtain ⟨n, rfl⟩ := hl s (List.mem_of_getElem? hs)
    rfl

omit [Kraken.Labels] in
theorem mask9_lits : ∀ s ∈ mask9, ∃ n, s = .lit n := by
  simp only [mask9, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

omit [Kraken.Labels] in
theorem mask8_lits : ∀ s ∈ mask8Lanes, ∃ n, s = .lit n := by
  simp only [mask8Lanes, List.mem_cons, List.not_mem_nil, or_false]
  rintro s (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

theorem eval_add_lit' {env : Env} {x : Sym} {a : BitVec 64} (hx : x.eval env = a) (b : Nat) :
    (Sym.bin .add .W64 x (.lit b)).eval env = a + BitVec.ofNat 64 b := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]

theorem eval_lit_add' {env : Env} {x : Sym} {a : BitVec 64} (hx : x.eval env = a) (b : Nat) :
    (Sym.bin .add .W64 (.lit b) x).eval env = BitVec.ofNat 64 b + a := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx]

omit [Kraken.Labels] in
theorem add_ofNat_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
/-- A write found in a list whose writes into region `r` are zero is zero. -/
theorem findWrite_zero {r i : Nat} : ∀ {ws : List Write} {v : Sym} {t : Nat},
    (ws.all fun w ↦ w.r != r || w.v == .lit 0) = true → findWrite r i ws = some (v, t) → v = .lit 0
  | [], _, _, _, h => by cases h
  | w :: ws, v, t, hz, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hz
    unfold findWrite at h
    split at h
    · rename_i hw
      cases h
      exact hz.1.resolve_left fun hne ↦ hne hw.1
    · exact findWrite_zero (by simpa using hz.2) h

theorem tableAddr_eq (t : Table) : tableAddr t = (Kraken.label! t.1).toBitVec := rfl

/-! ## The loop's invariant -/

/-- The slice's static facts at its entry `m0`, the state at `st`. -/
structure SlPre (st : BitVec 64) (m0 : MachineData) : Prop where
  frame : BlFrameOk m0
  stM : Mapped m0.dmem st stateBytes
  stNw : NoWrap st stateBytes
  apart : Apart st stateBytes (rspOf m0) blFrameBytes
  tabs : ∀ t ∈ sliceTables, TableOff m0.dmem t
      (fun p ↦ InRange st stateBytes p ∨ InRange (rspOf m0) blFrameBytes p)

/-- The bytes the slice may change: the state, the frame from `128`. -/
def SlW (st f : BitVec 64) (p : BitVec 64) : Prop :=
  InRange st stateBytes p ∨ InRange (f + 128#64) (blFrameBytes - 128) p

/-- **The loop's invariant** at directive `80`, lane `L`, word `w`. -/
structure SlOk (m0 : MachineData) (st : BitVec 64) (L w : Nat) (m : MachineData) : Prop where
  lt : L < 25 ∧ w < 8
  rsp : rspOf m = rspOf m0
  rax : reg m .rax = rspOf m0 + BitVec.ofNat 64 448
  rcx : reg m .rcx = rspOf m0 + BitVec.ofNat 64 320
  rsi : reg m .rsi = rspOf m0 + BitVec.ofNat 64 256
  r8 : reg m .r8 = rspOf m0 + BitVec.ofNat 64 224
  r9 : reg m .r9 = st + BitVec.ofNat 64 (192 + 4096 * L)
  r11 : reg m .r11 = BitVec.ofNat 64 (L + 1)
  r12 : reg m .r12 = st + BitVec.ofNat 64 (192 + 4096 * L + 8 * w)
  r13 : reg m .r13 = BitVec.ofNat 64 w
  rbp : reg m .rbp = reg m0 .rbp
  v9 : ∀ E, VecOk E mask9 (m.zmms.get512 .mm9)
  v4 : ∀ E, VecOk E mask8Lanes (m.zmms.get512 .mm4)
  zero : ∀ i < stateBytes, m.dmem.get? (st + BitVec.ofNat 64 i) = some 0
  same : SameOutside m0.dmem m.dmem (SlW st (rspOf m0))
  kept : Kept m0.dmem m.dmem
  df : m.df = false

variable {st : BitVec 64} {m0 : MachineData}

omit [Kraken.Labels] in
theorem sliceTables_ne : ∀ t ∈ sliceTables, 0 < t.2.length := by decide +kernel

omit [Kraken.Labels] in
theorem SlPre.mem_tables {t : Table} (ht : t ∈ sTables) :
    ∃ t0 ∈ sliceTables, t = (t0.1, t0.2, if t0.1 = ".LCPI207_4" then 32 else 1) := by
  simp only [sTables, List.mem_map] at ht
  obtain ⟨t0, h0, rfl⟩ := ht
  exact ⟨t0, h0, rfl⟩

/-- The frame and the constants at a state of the loop. -/
theorem SlPre.frameOk (h : SlPre st m0) {m : MachineData} (hrsp : rspOf m = rspOf m0)
    (hsame : SameOutside m0.dmem m.dmem (SlW st (rspOf m0))) (hkept : Kept m0.dmem m.dmem) :
    FrameOk sT m := by
  obtain ⟨hal, hfm, hfnw⟩ := h.frame
  have hw : ∀ p, SlW st (rspOf m0) p → InRange st stateBytes p ∨ InRange (rspOf m0) blFrameBytes p :=
    fun p hp ↦ hp.imp id fun hp' ↦ by
      unfold NoWrap blFrameBytes at hfnw
      have e : (rspOf m0 + 128#64).toNat = (rspOf m0).toNat + 128 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; unfold blFrameBytes; omega), e] at hp'
      rw [inRange_iff (by unfold blFrameBytes; omega)]
      unfold blFrameBytes at hp' ⊢
      omega
  refine ⟨hrsp ▸ hal, fun i hi ↦ hrsp ▸ hkept _ (hfm i hi), hrsp ▸ hfnw, ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · obtain ⟨t0, ht0, rfl⟩ := SlPre.mem_tables ht
    obtain ⟨hb, hnw, hal', hnot⟩ := h.tabs t0 ht0
    refine ⟨fun i hi ↦ ?_, hnw, ?_⟩
    · rw [tableAddr_eq, hsame _ fun hW ↦ hnot i hi (hw _ hW)]
      exact hb i hi
    · simp only [tableAddr_eq]
      split
      · rename_i he
        rw [he] at hal' ⊢
        simpa [ProverAsm.Statement.tableAlign] using hal'
      · exact Nat.mod_one _
  · obtain ⟨t0, ht0, rfl⟩ := SlPre.mem_tables ht
    obtain ⟨hb, hnw, -, hnot⟩ := h.tabs t0 ht0
    have hne : 0 < t0.2.length := sliceTables_ne t0 ht0
    rw [hrsp]
    exact (apart_of_not_inRange hne (by decide) hnw hfnw fun i hi hin ↦ hnot i hi (.inr hin)).symm

/-! ## An iteration's environment -/

/-- The row's 4040 bytes: from the state's word `8·w` of lane `L`'s 4096 bytes. -/
def rowsOf (st : BitVec 64) (L w : Nat) : List (BitVec 64 × Nat) :=
  [(st + BitVec.ofNat 64 (4096 * L + 8 * w), 4040)]

/-- The ghosts: `20` the word, `21` the lane plus one. -/
def vars80 (L w : Nat) : Nat → BitVec 64 := fun i ↦ if i = 20 then BitVec.ofNat 64 w else BitVec.ofNat 64 (L + 1)

/-- An iteration's environment. -/
def env80 (m : MachineData) (st : BitVec 64) (L w : Nat) : Env :=
  t80.env m (sT.regions m ++ rowsOf st L w) (vars80 L w)

theorem env80_regions (m : MachineData) (st : BitVec 64) (L w : Nat) :
    (env80 m st L w).regions = (rspOf m, 1248) :: (sT.constRegions ++ rowsOf st L w) := rfl

theorem env80_six (m : MachineData) (st : BitVec 64) (L w : Nat) :
    (env80 m st L w).regions[6]? = some (st + BitVec.ofNat 64 (4096 * L + 8 * w), 4040) := rfl

theorem env80_base0 (m : MachineData) (st : BitVec 64) (L w : Nat) :
    (env80 m st L w).base 0 = rspOf m := rfl

theorem env80_base6 (m : MachineData) (st : BitVec 64) (L w : Nat) :
    (env80 m st L w).base 6 = st + BitVec.ofNat 64 (4096 * L + 8 * w) :=
  Env.base_eq (env80_six m st L w)

/-- A region of the environment: the frame, a constant, or the row. -/
theorem env80_get {m : MachineData} {L w r : Nat} {b : BitVec 64} {n : Nat}
    (h : (env80 m st L w).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = rspOf m ∧ n = 1248) ∨
      (1 ≤ r ∧ r ≤ 5 ∧ ∃ t ∈ sTables, b = tableAddr t ∧ n = t.2.1.length) ∨
      (r = 6 ∧ b = st + BitVec.ofNat 64 (4096 * L + 8 * w) ∧ n = 4040) := by
  rw [env80_regions] at h
  rcases r with _ | r
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  simp only [List.getElem?_cons_succ] at h
  have hl : sT.constRegions.length = 5 := rfl
  by_cases hr : r < 5
  · rw [List.getElem?_append_left (by omega)] at h
    simp only [Setting.constRegions, List.getElem?_map, Option.map_eq_some_iff,
      Prod.mk.injEq] at h
    obtain ⟨t, ht, rfl, rfl⟩ := h
    exact .inr (.inl ⟨by omega, by omega, t, List.mem_of_getElem? ht, rfl, rfl⟩)
  · rw [List.getElem?_append_right (by omega), hl] at h
    rcases hr' : r - 5 with _ | j
    · rw [hr'] at h
      simp only [rowsOf, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inr (.inr ⟨by omega, h.1.symm, h.2.symm⟩)
    · rw [hr'] at h
      simp [rowsOf] at h

omit [Kraken.Labels] in
/-- The row is in the state. -/
theorem row_in {L w : Nat} (hL : L < 25) (hw : w < 8) {i : Nat}
    (hi : i < 4040) :
    st + BitVec.ofNat 64 (4096 * L + 8 * w) + BitVec.ofNat 64 i = st + BitVec.ofNat 64 (4096 * L + 8 * w + i) ∧
      4096 * L + 8 * w + i < stateBytes := by
  refine ⟨add_ofNat_ofNat _ _ _, ?_⟩
  unfold stateBytes
  omega

/-- **The iteration's environment is well formed.** -/
theorem env80_wf (h : SlPre st m0) {m : MachineData} {L w : Nat} (hlt : L < 25 ∧ w < 8)
    (hF : FrameOk sT m) (hrsp : rspOf m = rspOf m0) (hkept : Kept m0.dmem m.dmem) :
    (env80 m st L w).WFRo := by
  have hnw := h.stNw
  unfold NoWrap stateBytes at hnw
  have hap := h.apart
  unfold Apart stateBytes blFrameBytes at hap
  have ho : (st + BitVec.ofNat 64 (4096 * L + 8 * w)).toNat = st.toNat + (4096 * L + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  -- The row apart from a table.
  have hrowT : ∀ t ∈ sTables, Apart (st + BitVec.ofNat 64 (4096 * L + 8 * w)) 4040
      (tableAddr t) t.2.1.length := fun t ht ↦ by
    obtain ⟨t0, ht0, rfl⟩ := SlPre.mem_tables ht
    obtain ⟨-, htnw, -, hnot⟩ := h.tabs t0 ht0
    have hne : 0 < t0.2.length := sliceTables_ne t0 ht0
    have := apart_of_not_inRange hne (by decide) htnw h.stNw fun i hi hin ↦ hnot i hi (.inl hin)
    unfold Apart stateBytes at this
    unfold Apart
    rw [ho]
    simp only [tableAddr_eq]
    omega
  have hrowF : Apart (st + BitVec.ofNat 64 (4096 * L + 8 * w)) 4040 (rspOf m) 1248 := by
    unfold Apart
    rw [ho, hrsp]
    omega
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · have he' : e ∈ (env80 m st L w).regions := he
    obtain ⟨r, hr⟩ := List.getElem?_of_mem he'
    rcases env80_get (L := L) (w := w) (m := m) (st := st) (r := r) (b := e.1) (n := e.2) hr with
      ⟨-, h1, h2⟩ | ⟨-, -, t, ht, h1, h2⟩ | ⟨-, h1, h2⟩
    · rw [h1, h2]; exact ⟨hF.frame, hF.noWrap⟩
    · rw [h1, h2]; exact ⟨hF.consts.mapped ht, (hF.consts.tables t ht).2.1⟩
    · rw [h1, h2]
      refine ⟨fun i hi ↦ ?_, by unfold NoWrap; rw [ho]; omega⟩
      obtain ⟨e1, e2⟩ := row_in hlt.1 hlt.2 hi
      rw [e1]
      exact hkept _ (h.stM _ e2)
  · have hb0 : (env80 m st L w).regions[r]? = some (b, n) := hb
    have hb0' : (env80 m st L w).regions[r']? = some (b', n') := hb'
    have hro' : r ∉ [1, 2, 3, 4, 5] := hro
    rcases env80_get hb0 with ⟨rfl, rfl, rfl⟩ | ⟨h1, h5, -⟩ | ⟨rfl, rfl, rfl⟩
    · rcases env80_get hb0' with ⟨rfl, -, -⟩ | ⟨-, -, t, ht, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact absurd rfl hne
      · exact hF.consts.apart t ht
      · exact hrowF.symm
    · exfalso; apply hro'; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · rcases env80_get hb0' with ⟨-, rfl, rfl⟩ | ⟨-, -, t, ht, rfl, rfl⟩ | ⟨rfl, -, -⟩
      · exact hrowF
      · exact hrowT t ht
      · exact absurd rfl hne

/-- **The template describes the iteration's start.** -/
theorem match80 {m : MachineData} {L w : Nat} (hF : FrameOk sT m)
    (hax : reg m .rax = rspOf m + BitVec.ofNat 64 448) (hcx : reg m .rcx = rspOf m + BitVec.ofNat 64 320)
    (hsi : reg m .rsi = rspOf m + BitVec.ofNat 64 256) (h8 : reg m .r8 = rspOf m + BitVec.ofNat 64 224)
    (h12 : reg m .r12 = st + BitVec.ofNat 64 (192 + 4096 * L + 8 * w))
    (h13 : reg m .r13 = BitVec.ofNat 64 w) (h11 : reg m .r11 = BitVec.ofNat 64 (L + 1))
    (hv9 : ∀ E, VecOk E mask9 (m.zmms.get512 .mm9))
    (hv4 : ∀ E, VecOk E mask8Lanes (m.zmms.get512 .mm4)) :
    Match (env80 m st L w) t80.S m := by
  refine Tpl.match_of (t := t80) (regionsOk sT m (rowsOf st L w)) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_) (fun p hp ↦ by simp [t80, Setting.tpl] at hp) (fun w hw i hi ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [t80, Setting.tpl, regs80, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, Setting.regions, rspOf]
    · exact hax
    · exact hcx
    · exact hsi
    · exact h8
    · show reg m .r12 = (env80 m st L w).base 6 + BitVec.ofInt 64 192
      rw [env80_base6, h12, BitVec.ofInt_ofNat, add_ofNat_ofNat]
      congr 2
      omega
    · exact h13
    · exact h11
  · simp only [t80, Setting.tpl, Setting.labels, List.mem_map] at hp
    obtain ⟨⟨t, r⟩, hm, rfl⟩ := hp
    obtain ⟨hr, ht⟩ := mem_zipIdx_one hm
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    exact env_base_succ sT m (xs := rowsOf st L w) (vars := vars80 L w) (by simpa using ht)
  · simp only [t80, Setting.tpl, Setting.bounds, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_filterMap] at hp
    rcases hp with (rfl | rfl) | ⟨⟨t, r⟩, hm, he⟩
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show (rspOf m).toNat % 16 = 0
      have := hF.align; omega
    · exact align_bound (r := 0) (k := 5) (by decide) hF.align
    · split at he
      · rename_i h32
        cases he
        obtain ⟨hr, ht⟩ := mem_zipIdx_one hm
        obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at ht
        refine align_bound (r := r + 1) (k := 5) (by decide) ?_
        show ((env80 m st L w).base (r + 1)).toNat % 32 = 0
        rw [show (env80 m st L w).base (r + 1) = tableAddr t from
          env_base_succ sT m (xs := rowsOf st L w) (vars := vars80 L w) ht]
        have := (hF.consts.tables t (List.mem_of_getElem? ht)).2.2
        rwa [h32] at this
      · cases he
  · simp only [t80, Setting.tpl, List.nil_append] at hw
    simp only [Setting.words, List.mem_flatMap] at hw
    obtain ⟨⟨t, r⟩, hm, hw⟩ := hw
    obtain ⟨hr, ht⟩ := mem_zipIdx_one hm
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ht
    obtain ⟨k, rfl⟩ := mem_tableWords hw
    show m.dmem.get? ((env80 m st L w).base (r + 1) + BitVec.ofNat 64 (8 * k + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 (Nat.ofBytes (chunk t.2.1 k))) i)
    rw [show (env80 m st L w).base (r + 1) = tableAddr t from
      env_base_succ sT m (xs := rowsOf st L w) (vars := vars80 L w) ht,
      byteOf_ofBytes (chunk_length_le _ _) hi, chunk_getElem hi]
    exact (hF.consts.tables t (List.mem_of_getElem? ht)).1 _ _
  · simp only [t80, Setting.tpl, vregs80, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hv9 _
    · exact hv4 _

/-! ## An iteration -/

/-- **An iteration's memory**: the state stays zero; memory changes only in the state and the frame
from `128`, and stays mapped. -/
theorem leaf_mem (h : SlPre st m0) {m m' : MachineData} {L w : Nat} (hs : SlOk m0 st L w m)
    (hwf : (env80 m st L w).WFRo) {S : SState} (hm : Match (env80 m st L w) S m')
    (hW : writesWithin S lim80 = true) (hz : zeroIn 6 S = true) :
    (∀ i < stateBytes, m'.dmem.get? (st + BitVec.ofNat 64 i) = some 0) ∧
      SameOutside m0.dmem m'.dmem (SlW st (rspOf m0)) ∧ Kept m0.dmem m'.dmem := by
  have hnw := h.stNw
  unfold NoWrap stateBytes at hnw
  have hfnw := h.frame.2.2
  unfold NoWrap blFrameBytes at hfnw
  have hap := h.apart
  unfold Apart stateBytes blFrameBytes at hap
  have hlt := hs.lt
  have ho : (st + BitVec.ofNat 64 (4096 * L + 8 * w)).toNat = st.toNat + (4096 * L + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  -- The bytes the iteration may write: the row and the frame from `128`.
  let R : BitVec 64 → Prop := fun a ↦
    InRange (st + BitVec.ofNat 64 (4096 * L + 8 * w)) 4040 a ∨
      InRange (rspOf m0 + 128#64) (blFrameBytes - 128) a
  have hsame1 : SameOutside m.dmem m'.dmem R := by
    refine (hm.sameOutside_within hwf hW).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [lim80, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [show (env80 m st L w).regions[0]? = some (rspOf m, 1248) from rfl] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      right
      rw [hs.rsp] at h1 h2
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; unfold blFrameBytes; omega),
        toNat_add_ofNat _ _ (by omega)]
      unfold blFrameBytes
      omega
    · rw [env80_six] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      left
      rw [inRange_iff (by omega)]
      omega
  have hRW : ∀ a, R a → SlW st (rspOf m0) a := fun a ha ↦ ha.imp (fun ha ↦ by
      rw [inRange_iff (by omega)] at ha
      rw [inRange_iff (by unfold stateBytes; omega)]
      unfold stateBytes
      omega) id
  refine ⟨fun i hi ↦ ?_, (hs.same.trans (hsame1.mono hRW)).mono fun p hp ↦ hp.elim id id,
    hs.kept.trans (hm.kept_ro hwf)⟩
  have hi' : (st + BitVec.ofNat 64 i).toNat = st.toNat + i :=
    toNat_add_ofNat _ _ (by unfold stateBytes at hi; omega)
  by_cases hin : 4096 * L + 8 * w ≤ i ∧ i < 4096 * L + 8 * w + 4040
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4096 * L + 8 * w + j := ⟨i - (4096 * L + 8 * w), by omega⟩
    rw [← add_ofNat_ofNat, hm.mem 6 _ 4040 (env80_six m st L w) j (by omega)]
    unfold memByte
    split
    · rename_i v t hf
      rw [findWrite_zero hz hf]
      simp [Sym.eval, Sym.byteOf]
    · show m.dmem.get? _ = _
      rw [add_ofNat_ofNat]
      exact hs.zero _ hi
  · rw [hsame1 _ fun hR ↦ ?_]
    · exact hs.zero i hi
    unfold stateBytes at hi
    rcases hR with hR | hR
    · rw [inRange_iff (by omega), hi', ho] at hR
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; unfold blFrameBytes; omega),
        hi', toNat_add_ofNat _ _ (by omega)] at hR
      unfold blFrameBytes at hR
      omega

omit [Kraken.Labels] in
theorem lit_add_shift (a : BitVec 64) (x y : Nat) :
    BitVec.ofNat 64 y + (a + BitVec.ofNat 64 x) = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_comm, add_ofNat_ofNat]

/-- **The next iteration's invariant** from a leaf of an iteration: the leaf's shared facts, the
next lane and word, and their registers. -/
theorem next_ok (h : SlPre st m0) {m m' : MachineData} {L w : Nat} (hs : SlOk m0 st L w m)
    (hwf : (env80 m st L w).WFRo) {S : SState} (hm : Match (env80 m st L w) S m')
    (hc : common80 S = true) {L' w' : Nat} (hlt : L' < 25 ∧ w' < 8)
    (h9 : reg m' .r9 = st + BitVec.ofNat 64 (192 + 4096 * L'))
    (h11 : reg m' .r11 = BitVec.ofNat 64 (L' + 1))
    (h12 : reg m' .r12 = st + BitVec.ofNat 64 (192 + 4096 * L' + 8 * w'))
    (h13 : reg m' .r13 = BitVec.ofNat 64 w') : SlOk m0 st L' w' m' := by
  obtain ⟨hax, hcx, hsi, h8, hsp, hbp, hv9, hv4, hW, hz⟩ := common80_iff hc
  obtain ⟨hzero, hsame, hkept⟩ := leaf_mem h hs hwf hm hW hz
  have ptr0 : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (env80 m st L w) = rspOf m0 + BitVec.ofNat 64 o :=
    fun o ↦ by
      show (env80 m st L w).base 0 + BitVec.ofInt 64 (o : Int) = _
      rw [env80_base0, hs.rsp, BitVec.ofInt_natCast]
  exact
    { lt := hlt
      rsp := (hm.regs .rsp _ hsp).trans (ptr0 0) |>.trans (by simp)
      rax := (hm.regs .rax _ hax).trans (ptr0 448)
      rcx := (hm.regs .rcx _ hcx).trans (ptr0 320)
      rsi := (hm.regs .rsi _ hsi).trans (ptr0 256)
      r8 := (hm.regs .r8 _ h8).trans (ptr0 224)
      r9 := h9
      r11 := h11
      r12 := h12
      r13 := h13
      rbp := (hm.regs .rbp _ hbp).trans hs.rbp
      v9 := fun _ ↦ vecOk_lits mask9_lits (hm.vregs _ _ hv9)
      v4 := fun _ ↦ vecOk_lits mask8_lits (hm.vregs _ _ hv4)
      zero := hzero
      same := hsame
      kept := hkept
      df := hm.df.trans hs.df }

/-- The slice's end, from its start `m0`. -/
def SlEnd [Host] (k : Nat) (st : BitVec 64) (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = Host.addrOf (k + 372) ∧ BlSlicePost st m0 s.data

end

section
variable [Host] {k : Nat} {st : BitVec 64} {m0 : MachineData}

/-- **The loop**, from an iteration at lane `L` and word `w` to the slice's end. -/
theorem slice_loop (hp : Placed code k) (h : SlPre st m0) :
    ∀ n L w (s : MachineState), 200 - (8 * L + w) ≤ n → s.pc = Host.addrOf (k + 80) →
      SlOk m0 st L w s.data → Eventually (step1 Host.exe) (SlEnd k st m0) s
  | n, L, w, s, hn, hpc, hs => by
    have hlt := hs.lt
    have hF := SlPre.frameOk h hs.rsp hs.same hs.kept
    have hwf := env80_wf h hlt hF hs.rsp hs.kept
    have hm0 := match80 (st := st) (L := L) (w := w) hF (hs.rax.trans (by rw [hs.rsp]))
      (hs.rcx.trans (by rw [hs.rsp])) (hs.rsi.trans (by rw [hs.rsp])) (hs.r8.trans (by rw [hs.rsp]))
      hs.r12 hs.r13 hs.r11 hs.v9 hs.v4
    obtain ⟨c0, c1, c2, h9a, h11a, h12a, h13a, h9b, h11b, h12b, h13b⟩ := chk80
    have hv20 : (Sym.var 20).eval (env80 s.data st L w) = BitVec.ofNat 64 w := rfl
    have hv21 : (Sym.var 21).eval (env80 s.data st L w) = BitVec.ofNat 64 (L + 1) := rfl
    have hw1 := eval_add_lit hv20 1
    have hc8 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 20) (.lit 1)) (.lit 8)).eval
        (env80 s.data st L w) = decide (w + 1 = 8) := eval_cmp_eq hw1 (by omega) (by omega)
    have hc25 : (SBool.cmp .eq .W64 (.var 21) (.lit 25)).eval (env80 s.data st L w) =
        decide (L + 1 = 25) := eval_cmp_eq hv21 (by omega) (by omega)
    have hr9 : reg s.data .r9 = (Sym.reg .r9).eval (env80 s.data st L w) := rfl
    refine walk_then hp sw80 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0
      ⟨fun s' ⟨hm, hcs, hpc'⟩ ↦ ?_, fun s' ⟨hm, hcs, hpc'⟩ ↦ ?_, fun s' ⟨hm, hcs, hpc'⟩ ↦ ?_, trivial⟩
    · -- The next word.
      have hc : (!decide (w + 1 = 8)) = true := by rw [← hc8]; exact hcs.1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      cases n with
      | zero => omega
      | succ n =>
        refine slice_loop hp h n L (w + 1) s' (by omega) hpc' (next_ok h hs hwf hm c0 ⟨hlt.1, by omega⟩
          ((hm.regs .r9 _ h9a).trans hs.r9) ((hm.regs .r11 _ h11a).trans hv21) ?_
          ((hm.regs .r13 _ h13a).trans hw1))
        refine (hm.regs .r12 _ h12a).trans ?_
        show (env80 s.data st L w).base 6 + BitVec.ofInt 64 200 = _
        rw [env80_base6, BitVec.ofInt_ofNat, add_ofNat_ofNat,
          show 4096 * L + 8 * w + 200 = 192 + 4096 * L + 8 * (w + 1) by omega]
    · -- The next lane.
      have hc : (!decide (L + 1 = 25)) = true := by rw [← hc25]; exact hcs.1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      have hc' : (!decide (w + 1 = 8)) = false := by rw [← hc8]; exact hcs.2.1
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc'
      have h9 : reg s'.data .r9 = st + BitVec.ofNat 64 (192 + 4096 * (L + 1)) := by
        refine (hm.regs .r9 _ h9b).trans ?_
        rw [eval_lit_add' (hr9.symm.trans hs.r9), lit_add_shift,
          show 192 + 4096 * L + 4096 = 192 + 4096 * (L + 1) by omega]
      cases n with
      | zero => omega
      | succ n =>
        refine slice_loop hp h n (L + 1) 0 s' (by omega) hpc' (next_ok h hs hwf hm c1 ⟨by omega, by omega⟩
          h9 ((hm.regs .r11 _ h11b).trans (eval_add_lit hv21 1)) ?_ (hm.regs .r13 _ h13b))
        refine (hm.regs .r12 _ h12b).trans ?_
        rw [eval_lit_add' (hr9.symm.trans hs.r9), lit_add_shift,
          show 192 + 4096 * L + 4096 = 192 + 4096 * (L + 1) + 8 * 0 by omega]
    · -- The loop's exit.
      have hc' : (!decide (w + 1 = 8)) = false := by rw [← hc8]; exact hcs.2.1
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc'
      obtain ⟨-, -, -, -, hsp, hbp, -, -, hW, hz⟩ := common80_iff c2
      obtain ⟨hzero, hsame, hkept⟩ := leaf_mem h hs hwf hm hW hz
      refine .done _ ⟨hpc', ?_, (hm.regs .rbp _ hbp).trans hs.rbp, hm.df.trans hs.df,
        fun j hj ↦ ?_, hsame, hkept⟩
      · refine (hm.regs .rsp _ hsp).trans ?_
        show (env80 s.data st L w).base 0 + BitVec.ofInt 64 0 = _
        rw [env80_base0, hs.rsp]
        simp
      · refine wordAt_of_digits (by simp) fun i hi ↦ ?_
        rw [add_ofNat_ofNat, hzero _ (by unfold stateBytes; omega)]
        simp

/-- **The slice** (`62 → 372`): on no inputs, the state stays zero. -/
public theorem bl_slice_spec (hp : Placed code k) : BlSliceSpec k := by
  intro st m ⟨hF, hbx, hstM, hstNw, hap, hz, htab, hdf⟩
  have h : SlPre st m := ⟨hF, hstM, hstNw, hap, htab⟩
  have hF' := SlPre.frameOk h rfl (SameOutside.refl _ _) (Kept.refl _)
  let env := sT.env m [] fun _ ↦ st
  have hwf : env.WFRo := env_wf (xs := []) hF' fun _ h ↦ by cases h
  have hm : Match env t62.S m := tpl_match (xs := []) hF' (fun p hp ↦ by
      simp only [List.mem_singleton] at hp; subst hp; exact hbx)
    (fun p hp ↦ by cases hp) (fun w hw ↦ by cases hw) (fun p hp ↦ by cases hp)
  have hzero : ∀ i < stateBytes, m.dmem.get? (st + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
    have := ProverAsm.Runtime.WordAt.byte (hz (i / 8) (by unfold stateBytes at hi; omega)) (i := i % 8) (by omega)
    rw [add_ofNat_ofNat, show 8 * (i / 8) + i % 8 = i by omega] at this
    rw [this]
    simp
  obtain ⟨hax, hcx, hsi, h8, h9, h11, h12, h13, hsp, hbp, hv9, hv4, hW⟩ := chk62
  refine walk_then hp sw62 hwf ⟨trivial, trivial⟩ rfl hm ⟨fun s ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hsame0 : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
    hm1.sameOutside_within hwf (lim := []) hW p (by simp)
  have ptr0 : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval env = rspOf m + BitVec.ofNat 64 o := fun o ↦ by
    show env.base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [show env.base 0 = rspOf m from rfl, BitVec.ofInt_natCast]
  have hr9 : (Sym.bin .add .W64 (.var 22) (.lit 192)).eval env = st + BitVec.ofNat 64 192 :=
    eval_add_lit' rfl 192
  refine slice_loop hp h _ 0 0 s (Nat.le_refl _) hpc
    { lt := by decide
      rsp := (hm1.regs .rsp _ hsp).trans (ptr0 0) |>.trans (by simp)
      rax := (hm1.regs .rax _ hax).trans (ptr0 448)
      rcx := (hm1.regs .rcx _ hcx).trans (ptr0 320)
      rsi := (hm1.regs .rsi _ hsi).trans (ptr0 256)
      r8 := (hm1.regs .r8 _ h8).trans (ptr0 224)
      r9 := (hm1.regs .r9 _ h9).trans hr9
      r11 := hm1.regs .r11 _ h11
      r12 := (hm1.regs .r12 _ h12).trans hr9
      r13 := hm1.regs .r13 _ h13
      rbp := hm1.regs .rbp _ hbp
      v9 := fun _ ↦ vecOk_lits mask9_lits (hm1.vregs _ _ hv9)
      v4 := fun _ ↦ vecOk_lits mask8_lits (hm1.vregs _ _ hv4)
      zero := fun i hi ↦ by rw [hsame0]; exact hzero i hi
      same := fun p _ ↦ hsame0 p
      kept := fun p hp ↦ by rw [hsame0]; exact hp
      df := hm1.df.trans (ProverAsm.Runtime.CallRule.df hdf) }

end

end ProverAsm.Witness.X64.BlockLanes.Into
