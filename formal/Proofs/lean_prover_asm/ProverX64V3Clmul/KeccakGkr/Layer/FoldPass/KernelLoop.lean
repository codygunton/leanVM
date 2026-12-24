module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Interfaces
public import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverAsm.Runtime.LibcWitness.Heap

/-!
# `fold_row`'s loop, by induction over its iterations (x86-64)

Both kernels of `FoldPass.Interfaces` end in a loop of `400` iterations, each the four entries
`4i … 4i + 3` of the row: RDX the counter (`d0 + 32 i`), the `N + 1` rows read at their registers
plus RDX (`12800` bytes a word), the destination written at R11 plus RDX, the split constants read
from the frame. A `KLoop` describes such a loop; `KLoop.Walk` is what the symbolic walk of one
iteration shows (the instances decide it), and `KLoop.loop` the loop: from its head, with the
values `KLoop.Vals` of each iteration's words (the instances' algebra), it reaches its exit with
the row written.

The walk's regions: `0` the frame (`kFrame` bytes from RSP), `1` the destination's window (`25632`
bytes at R11 plus `32 i`), `b + 2` row `b`'s window (read only). Its ghosts: `78` RDX, `79` R11,
`80 + b` row `b`'s register.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass (rowBytes rowWords)

@[expose] public section

/-- A window of a row: three words of four entries, `12800` bytes apart. -/
abbrev winBytes : Nat := 25632

/-- **A kernel's loop**: `N + 1` rows at the registers `rs` (`lo` first), RDX `d0` at the first
iteration and `cEnd` after the last, the vector registers `vr` read as they are, the frame's
bytes `scr` (from, to) written. -/
structure KLoop where
  N : Nat
  rs : List Reg64
  d0 : Int
  cEnd : Nat
  vr : List RegMm := []
  scr : List (Nat × Nat) := []

namespace KLoop

variable (L : KLoop)

/-- Row `b`'s register. -/
def rowReg (b : Nat) : Reg64 := L.rs.getD b .rax

/-- An iteration's template. -/
def T : Tpl where
  sizes := kFrame :: winBytes :: (List.range (L.N + 1)).map fun _ ↦ winBytes
  ro := List.range' 2 (L.N + 1)
  regs := [(.rsp, .ptr 0 0), (.r11, .var 79), (.rdx, .var 78)] ++
    (List.range (L.N + 1)).map fun b ↦ (L.rowReg b, .var (80 + b))
  aliases := (.bin .add .W64 (.var 79) (.var 78), 1, L.d0) ::
    (List.range (L.N + 1)).map fun b ↦ (.bin .add .W64 (.var (80 + b)) (.var 78), b + 2, L.d0)
  vregs := L.vr.map fun r ↦ (r, (List.range 8).map (Sym.vreg r))

/-- The back edge's condition: RDX plus `32` is not `cEnd`. -/
def cond : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 32) (.var 78)) (.lit L.cEnd))

/-- The bytes an iteration writes: the destination's four entries of each word, the frame's
`scr`. -/
def lim : List (Nat × Nat × Nat) :=
  [(1, 0, 32), (1, 12800, 12832), (1, 25600, 25632)] ++ L.scr.map fun s ↦ (0, s.1, s.2)

/-- **What the walk of an iteration shows**: from the head, back to it while RDX plus `32` is not
`cEnd`, else to `out`; RDX `32` more, the other registers and the vector registers `vr` kept;
writes only in `lim`, word `k` of entry `t` of the destination's window `outW k t`; RDX plus `32`
is `cEnd` after the last iteration only. -/
structure Walk (code : List Directive) (jt : List (Nat × Nat)) (head out : Nat) (S0 : SState)
    (outW : ℕ → ℕ → Sym) : Prop where
  leaves : run code jt [head, out] head L.T.S =
    some [⟨[(L.cond, true)], S0, .at head⟩, ⟨[(L.cond, false)], S0, .at out⟩]
  some : ∀ r ∈ allRegs, (L.T.S.reg r).isSome = true
  rdx : S0.reg .rdx = some (.bin .add .W64 (.lit 32) (.var 78))
  regs : ∀ r ∈ allRegs, r ≠ .rdx → S0.reg r = L.T.S.reg r
  vregs : ∀ r ∈ L.vr, S0.vreg r = L.T.S.vreg r
  within : writesWithin S0 L.lim = true
  dst : ∀ k < 3, ∀ t < 4, ∀ q < 8, findWrite 1 (12800 * k + 8 * t + q) S0.mem = some (outW k t, q)
  rowRdx : ∀ b < L.N + 1, L.rowReg b ≠ .rdx
  scr : ∀ s ∈ L.scr, s.2 ≤ kFrame
  cond : ∀ i < 400, (BitVec.ofNat 64 32 + (BitVec.ofInt 64 L.d0 + BitVec.ofNat 64 (32 * i)) =
    BitVec.ofNat 64 L.cEnd ↔ i = 399)

/-- RDX at iteration `i`. -/
def rdxAt (i : Nat) : BitVec 64 := BitVec.ofInt 64 L.d0 + BitVec.ofNat 64 (32 * i)

/-- Row `b`'s address at the loop's head `m0`. -/
def row (m0 : MachineData) (b : Nat) : BitVec 64 := reg m0 (L.rowReg b)

/-- The regions at iteration `i`. -/
def regions (m0 : MachineData) (i : Nat) : List (BitVec 64 × Nat) :=
  (rspOf m0, kFrame) :: (reg m0 .r11 + BitVec.ofNat 64 (32 * i), winBytes) ::
    (List.range (L.N + 1)).map fun b ↦ (L.row m0 b + BitVec.ofNat 64 (32 * i), winBytes)

/-- The ghosts at iteration `i`. -/
def vars (m0 : MachineData) (i : Nat) : Nat → BitVec 64 := fun v ↦
  if v = 78 then L.rdxAt i else if v = 79 then reg m0 .r11 else L.row m0 (v - 80)

/-- The environment of iteration `i` at `m`. -/
def env [Kraken.Labels] (m0 m : MachineData) (i : Nat) : Env :=
  L.T.env m (L.regions m0 i) (L.vars m0 i)

/-- The bytes the loop writes: the destination's row, the frame's `scr`. -/
def Written (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m0 .r11) rowBytes p ∨ ∃ s ∈ L.scr, InRange (rspOf m0 + BitVec.ofNat 64 s.1) (s.2 - s.1) p

/-- **At the loop's head**: the rows, the destination and the frame mapped, not wrapping, the
destination apart from the rows and the frame, the frame from the rows; RDX `d0`. -/
structure Pre (m0 : MachineData) : Prop where
  rows : ∀ b < L.N + 1, Mapped m0.dmem (L.row m0 b) rowBytes ∧ NoWrap (L.row m0 b) rowBytes
  dst : Mapped m0.dmem (reg m0 .r11) rowBytes
  dstNoWrap : NoWrap (reg m0 .r11) rowBytes
  dstRows : ∀ b < L.N + 1, Apart (reg m0 .r11) rowBytes (L.row m0 b) rowBytes
  frame : Mapped m0.dmem (rspOf m0) kFrame
  frameNoWrap : NoWrap (rspOf m0) kFrame
  dstFrame : Apart (reg m0 .r11) rowBytes (rspOf m0) kFrame
  frameRows : ∀ b < L.N + 1, Apart (rspOf m0) kFrame (L.row m0 b) rowBytes
  rdx : reg m0 .rdx = BitVec.ofInt 64 L.d0

/-- **After `i` iterations**, from the head `m0`: the registers but RDX and the vector registers
`vr`'s lanes `m0`'s, RDX `rdxAt i`; memory as at `m0` outside `Written`, kept; the destination's
entries below `4 i` of each word the row `W`'s. -/
structure Ok (W : ℕ → ℕ) (m0 m : MachineData) (i : Nat) : Prop where
  le : i ≤ 400
  regs : ∀ r, r ≠ .rdx → reg m r = reg m0 r
  rdx : reg m .rdx = L.rdxAt i
  zmm : ∀ r ∈ L.vr, ∀ j < 8, lane64 (m.zmms.get512 r) j = lane64 (m0.zmms.get512 r) j
  df : m.df = m0.df
  same : SameOutside m0.dmem m.dmem (L.Written m0)
  kept : Kept m0.dmem m.dmem
  done : ∀ k < 3, ∀ j < 4 * i,
    WordAt m.dmem (reg m0 .r11 + BitVec.ofNat 64 (8 * (1600 * k + j))) 8 (W (1600 * k + j))

/-- **The iterations' values**: word `k` of entry `t` of iteration `i`'s window is the row's word
`1600 k + 4 i + t`. -/
def Vals [Kraken.Labels] (W : ℕ → ℕ) (m0 : MachineData) (outW : ℕ → ℕ → Sym) : Prop :=
  ∀ m i, i < 400 → L.Ok W m0 m i → ∀ k < 3, ∀ t < 4,
    (outW k t).eval (L.env m0 m i) = BitVec.ofNat 64 (W (1600 * k + (4 * i + t)))

end KLoop

end

/-! ## An iteration -/

public section

namespace KLoop

variable {L : KLoop} {m0 m d : MachineData} {i : Nat} {W : ℕ → ℕ}

theorem vars_78 : L.vars m0 i 78 = L.rdxAt i := rfl

theorem vars_79 : L.vars m0 i 79 = reg m0 .r11 := rfl

theorem vars_row (b : Nat) : L.vars m0 i (80 + b) = L.row m0 b := by
  simp only [vars, if_neg (show 80 + b ≠ 78 by omega), if_neg (show 80 + b ≠ 79 by omega),
    Nat.add_sub_cancel_left]

theorem rdxAt_succ (i : Nat) : BitVec.ofNat 64 32 + L.rdxAt i = L.rdxAt (i + 1) := by
  rw [rdxAt, rdxAt, Nat.mul_add_one, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 32),
    BitVec.add_assoc]

theorem regions_get {r : Nat} {e : BitVec 64 × Nat} (h : (L.regions m0 i)[r]? = some e) :
    (r = 0 ∧ e = (rspOf m0, kFrame)) ∨
      (r = 1 ∧ e = (reg m0 .r11 + BitVec.ofNat 64 (32 * i), winBytes)) ∨
      ∃ b < L.N + 1, r = b + 2 ∧ e = (L.row m0 b + BitVec.ofNat 64 (32 * i), winBytes) := by
  rcases r with _ | _ | b
  · exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  · by_cases hb : b < L.N + 1
    · simp [regions, hb] at h
      subst h
      exact .inr (.inr ⟨b, hb, rfl, rfl⟩)
    · simp [regions, hb] at h

/-- A window at iteration `i < 400`: its address's number. -/
theorem win_toNat {a : BitVec 64} (ha : NoWrap a rowBytes) (hi : i < 400) :
    (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i :=
  toNat_add_ofNat a (32 * i) (by unfold NoWrap at ha; omega)

theorem win_ok {d0 : DataMem} {dm : DataMem} {a : BitVec 64} (hk : Kept d0 dm)
    (hm : Mapped d0 a rowBytes) (ha : NoWrap a rowBytes) (hi : i < 400) :
    Mapped dm (a + BitVec.ofNat 64 (32 * i)) winBytes ∧
      NoWrap (a + BitVec.ofNat 64 (32 * i)) winBytes := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [addr_add]
    exact hk _ (hm _ (by omega))
  · unfold NoWrap at *
    rw [win_toNat ha hi]
    omega

theorem apart_win {a b : BitVec 64} {n : Nat} (h : Apart a n b rowBytes) (hb : NoWrap b rowBytes)
    (hi : i < 400) : Apart a n (b + BitVec.ofNat 64 (32 * i)) winBytes := by
  unfold Apart at *
  rw [win_toNat hb hi]
  omega

theorem apart_win2 {a b : BitVec 64} (h : Apart a rowBytes b rowBytes) (ha : NoWrap a rowBytes)
    (hb : NoWrap b rowBytes) (hi : i < 400) :
    Apart (a + BitVec.ofNat 64 (32 * i)) winBytes (b + BitVec.ofNat 64 (32 * i)) winBytes := by
  unfold Apart at *
  rw [win_toNat ha hi, win_toNat hb hi]
  omega

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := h.symm

theorem regionsOk_map (w : Nat) (g : Nat → BitVec 64) :
    ∀ l : List Nat, RegionsOk (l.map fun _ ↦ w) (l.map fun b ↦ (g b, w))
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_map w g l⟩

theorem vlookup_vr {r : RegMm} : ∀ {l : List RegMm}, r ∈ l →
    vlookup r (l.map fun r ↦ (r, (List.range 8).map (Sym.vreg r))) =
      some ((List.range 8).map (Sym.vreg r))
  | [], h => absurd h List.not_mem_nil
  | r' :: l, h => by
    simp only [List.map_cons, vlookup]
    split_ifs with he
    · subst he; rfl
    · exact vlookup_vr (List.mem_of_ne_of_mem (Ne.symm he) h)

theorem T_vreg {r : RegMm} (hr : r ∈ L.vr) :
    L.T.S.vreg r = some ((List.range 8).map (Sym.vreg r)) :=
  vlookup_vr hr

section
variable [Kraken.Labels]

theorem env_base1 : (L.env m0 m i).base 1 = reg m0 .r11 + BitVec.ofNat 64 (32 * i) := rfl

theorem env_regions1 :
    (L.env m0 m i).regions[1]? = some (reg m0 .r11 + BitVec.ofNat 64 (32 * i), winBytes) := rfl

/-- **The environment is well formed.** -/
theorem wf (hp : L.Pre m0) (h : L.Ok W m0 m i) (hi : i < 400) : (L.env m0 m i).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp he
    rcases regions_get hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨b, hb, -, rfl⟩
    · exact ⟨fun t ht ↦ h.kept _ (hp.frame t ht), hp.frameNoWrap⟩
    · exact win_ok h.kept hp.dst hp.dstNoWrap hi
    · exact win_ok h.kept (hp.rows b hb).1 (hp.rows b hb).2 hi
  · have hrow : ∀ b, b < L.N + 1 → Apart (rspOf m0) kFrame
        (L.row m0 b + BitVec.ofNat 64 (32 * i)) winBytes ∧
        Apart (reg m0 .r11 + BitVec.ofNat 64 (32 * i)) winBytes
          (L.row m0 b + BitVec.ofNat 64 (32 * i)) winBytes := fun b hb ↦
      ⟨apart_win (hp.frameRows b hb) (hp.rows b hb).2 hi,
        apart_win2 (hp.dstRows b hb) hp.dstNoWrap (hp.rows b hb).2 hi⟩
    have hfd : Apart (rspOf m0) kFrame (reg m0 .r11 + BitVec.ofNat 64 (32 * i)) winBytes :=
      apart_win (apart_symm hp.dstFrame) hp.dstNoWrap hi
    rcases regions_get hb with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨c, hc, rfl, he⟩
    · cases he
      rcases regions_get hb' with ⟨rfl, -⟩ | ⟨-, he'⟩ | ⟨c, hc, -, he'⟩
      · exact absurd rfl hne
      · cases he'; exact hfd
      · cases he'; exact (hrow c hc).1
    · cases he
      rcases regions_get hb' with ⟨-, he'⟩ | ⟨rfl, -⟩ | ⟨c, hc, -, he'⟩
      · cases he'; exact apart_symm hfd
      · exact absurd rfl hne
      · cases he'; exact (hrow c hc).2
    · exact absurd (List.mem_range'_1.mpr ⟨by omega, by omega⟩) hro

/-- **The machine state is the template's.** -/
theorem match_ {code : List Directive} {jt : List (Nat × Nat)} {head out : Nat} {S0 : SState}
    {outW : ℕ → ℕ → Sym} (hw : L.Walk code jt head out S0 outW) (h : L.Ok W m0 m i) :
    Match (L.env m0 m i) L.T.S m := by
  refine Tpl.match_of ⟨rfl, rfl, regionsOk_map _ _ _⟩ (fun p hp ↦ ?_)
    (fun p hp ↦ by simp [T] at hp) (fun p hp ↦ by simp [T] at hp) (fun p hp ↦ ?_)
    (fun w hw ↦ by simp [T] at hw) (fun p hp ↦ ?_)
  · simp only [T, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨b, hb, rfl⟩
    · show reg m .rsp = (L.env m0 m i).base 0 + BitVec.ofInt 64 0
      rw [h.regs .rsp (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show reg m .r11 = L.vars m0 i 79
      rw [h.regs .r11 (by decide), vars_79]
    · show reg m .rdx = L.vars m0 i 78
      rw [h.rdx, vars_78]
    · show reg m (L.rowReg b) = L.vars m0 i (80 + b)
      rw [h.regs _ (hw.rowRdx b hb), vars_row]
      rfl
  · simp only [T, List.mem_cons, List.mem_map, List.mem_range] at hp
    rcases hp with rfl | ⟨b, hb, rfl⟩
    · show BinOp.apply .add .W64 (L.vars m0 i 79) (L.vars m0 i 78) =
        (reg m0 .r11 + BitVec.ofNat 64 (32 * i)) + BitVec.ofInt 64 L.d0
      rw [BinOp.apply, low_W64, low_W64, ext_W64, vars_79, vars_78, rdxAt,
        BitVec.add_comm (BitVec.ofInt 64 L.d0), BitVec.add_assoc]
    · have hbase : (L.env m0 m i).base (b + 2) = L.row m0 b + BitVec.ofNat 64 (32 * i) := by
        simp [env, Tpl.env, Env.ofMachine, Env.base, regions, hb]
      show BinOp.apply .add .W64 (L.vars m0 i (80 + b)) (L.vars m0 i 78) =
        (L.env m0 m i).base (b + 2) + BitVec.ofInt 64 L.d0
      rw [hbase, BinOp.apply, low_W64, low_W64, ext_W64, vars_row, vars_78, rdxAt,
        BitVec.add_comm (BitVec.ofInt 64 L.d0), BitVec.add_assoc]
  · simp only [T, List.mem_map] at hp
    obtain ⟨r, -, rfl⟩ := hp
    intro j hj
    have hj8 : j < 8 := by omega
    simp [vlaneAt, hj8, Sym.eval, env, Tpl.env, Env.ofMachine]

/-- The registers but RDX are kept by an iteration. -/
theorem regs_next {code : List Directive} {jt : List (Nat × Nat)} {head out : Nat} {S0 : SState}
    {outW : ℕ → ℕ → Sym} (hw : L.Walk code jt head out S0 outW) (h : L.Ok W m0 m i)
    (hm : Match (L.env m0 m i) S0 d) {r : Reg64} (hr : r ≠ .rdx) : reg d r = reg m r := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hw.some r (mem_allRegs r))
  exact (match_ hw h).reg_eq hm hv ((hw.regs r (mem_allRegs r) hr).trans hv)

/-- The condition at iteration `i`. -/
theorem cond_eval {code : List Directive} {jt : List (Nat × Nat)} {head out : Nat} {S0 : SState}
    {outW : ℕ → ℕ → Sym} (hw : L.Walk code jt head out S0 outW) (hi : i < 400) :
    L.cond.eval (L.env m0 m i) = !decide (i = 399) := by
  have e : L.cond.eval (L.env m0 m i) =
      !(BitVec.ofNat 64 32 + L.rdxAt i == BitVec.ofNat 64 L.cEnd) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (L.vars m0 i 78))
      (BitVec.ofNat 64 L.cEnd))) = _
    rw [CmpOp.apply, BinOp.apply, low_W64, low_W64, low_W64, low_W64, ext_W64, vars_78]
  rw [e]
  congr 1
  by_cases h399 : i = 399
  · simp only [h399, decide_true, beq_iff_eq]
    exact (hw.cond i hi).2 h399
  · simp only [h399, decide_false]
    exact beq_false_of_ne fun he ↦ h399 ((hw.cond i hi).1 he)

/-- The bytes an iteration writes lie in `Written`. -/
theorem lim_written {code : List Directive} {jt : List (Nat × Nat)} {head out : Nat}
    {S0 : SState} {outW : ℕ → ℕ → Sym} (hw : L.Walk code jt head out S0 outW) (hp : L.Pre m0)
    (hi : i < 400) {a : BitVec 64}
    (ha : ∃ p ∈ L.lim, ∃ b sz, (L.env m0 m i).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) : L.Written m0 a := by
  obtain ⟨p, hp', b, sz, hb, h1, h2⟩ := ha
  have hd := hp.dstNoWrap
  have hf := hp.frameNoWrap
  unfold NoWrap at hd hf
  simp only [lim, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp'
  rcases hp' with (rfl | rfl | rfl) | ⟨s, hs, rfl⟩
  all_goals first
    | (have hb' : (reg m0 .r11 + BitVec.ofNat 64 (32 * i), winBytes) = (b, sz) := Option.some.inj hb
       cases hb'
       left
       rw [inRange_iff (by omega)]
       rw [win_toNat hp.dstNoWrap hi] at h1 h2
       simp only at h1 h2
       omega)
    | (have hb' : (rspOf m0, kFrame) = (b, sz) := Option.some.inj hb
       cases hb'
       right
       have hs2 := hw.scr s hs
       simp only at h1 h2
       refine ⟨s, hs, ?_⟩
       rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
         toNat_add_ofNat _ _ (by omega)]
       omega)

end

section
variable [Kraken.Labels]

/-- The destination's word `j` of word `k`: its address's number. -/
theorem dst_toNat (hp : L.Pre m0) {k j t : Nat} (hk : k < 3) (hj : j < 1600) (ht : t < 8) :
    (reg m0 .r11 + BitVec.ofNat 64 (8 * (1600 * k + j)) + BitVec.ofNat 64 t).toNat =
      (reg m0 .r11).toNat + (8 * (1600 * k + j) + t) := by
  have hd := hp.dstNoWrap
  unfold NoWrap at hd
  rw [addr_add, toNat_add_ofNat _ _ (by omega)]

/-- **The next iteration's head.** -/
theorem next {code : List Directive} {jt : List (Nat × Nat)} {head out : Nat} {S0 : SState}
    {outW : ℕ → ℕ → Sym} (hw : L.Walk code jt head out S0 outW) (hp : L.Pre m0)
    (hval : L.Vals W m0 outW) (hW : ∀ n < rowWords, W n < 2 ^ 64) (h : L.Ok W m0 m i)
    (hi : i < 400) (hm : Match (L.env m0 m i) S0 d) : L.Ok W m0 d (i + 1) := by
  have hwf := wf hp h hi
  have hsame := hm.sameOutside_within hwf hw.within
  have hd := hp.dstNoWrap
  unfold NoWrap at hd
  refine ⟨hi, fun r hr ↦ (regs_next hw h hm hr).trans (h.regs r hr), ?_, fun r hr j hj ↦ ?_,
    hm.df.trans h.df, ?_, h.kept.trans (hm.kept_ro hwf), fun k hk j hj ↦ ?_⟩
  · rw [hm.regs .rdx _ hw.rdx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (L.vars m0 i 78) = _
    rw [BinOp.apply, low_W64, low_W64, ext_W64, vars_78, rdxAt_succ]
  · have hv := hm.vregs r _ (by rw [hw.vregs r hr]; exact T_vreg hr) j (by omega)
    rw [hv, ← h.zmm r hr j hj]
    simp [vlaneAt, hj, Sym.eval, env, Tpl.env, Env.ofMachine]
  · exact (h.same.trans hsame).mono fun p hp' ↦ hp'.elim id (lim_written hw hp hi)
  · by_cases hj' : j < 4 * i
    · -- an entry of an earlier iteration: kept
      refine (h.done k hk j hj').of_agree fun t ht ↦ hsame _ fun hin ↦ ?_
      have hx := dst_toNat hp hk (by omega) ht
      rcases lim_written hw hp hi hin with hin | ⟨s, hs, hin⟩
      · -- the destination's bytes of this iteration are not those of an earlier one
        obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
        simp only [lim, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hq
        sorry
      · sorry
    · -- an entry of this iteration
      sorry

end

end KLoop

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
