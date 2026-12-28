module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkSlot
public meta import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkSlot
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Rehash
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
import ProverAsm.Heavy

/-!
# `Segment::over` (x86-64): what the body does, cut by cut

The leaves expected of the walk from each cut outside the loops (the probes', `WalkProbe`,
`WalkSeed`, and the slot search's, `WalkSlot`): their conditions, stops and the values of their
registers and writes, checked by the kernel (`walk_*`). `walk_exp` runs a walk with its expected
leaves.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL)

@[expose] public section

/-- An expected leaf: its conditions, its stop, a test of its state. -/
structure Exp where
  conds : List (SBool × Bool)
  stop : Stop
  ok : SState → Bool

/-- The leaves are the expected ones, in order. -/
def chkL : List Leaf → List Exp → Bool
  | [], [] => true
  | lf :: lv, e :: es => (lf.conds == e.conds && lf.stop == e.stop && e.ok lf.S) && chkL lv es
  | _, _ => false

/-- A walk's leaves are the expected ones. -/
def chk (r : Option (List Leaf)) (es : List Exp) : Bool :=
  match r with
  | some lv => chkL lv es
  | none => false

/-- The test of a leaf's state: RSP at the frame's offset `rsp`; RDI the segment if `s`; the
registers `ks` their atoms; the vector registers `vr`, the registers `rv` and the writes `mem` as
given. -/
def ok (s : Bool) (rsp : Int) (ks : List Reg64) (vr : List (RegMm × List Sym))
    (rv : List (Reg64 × Sym)) (mem : List Write) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 rsp) && (!s || S.reg .rdi == some (.ptr 1 0)) &&
    ks.all (fun r ↦ S.reg r == some (.reg r)) && vr.all (fun p ↦ S.vreg p.1 == some p.2) &&
    rv.all (fun p ↦ S.reg p.1 == some p.2) && S.mem == mem

/-- What a leaf whose state passes `ok` says of the machine. -/
structure OkAt [Kraken.Labels] (env : Env) (s : Bool) (rsp : Int) (ks : List Reg64)
    (vr : List (RegMm × List Sym)) (rv : List (Reg64 × Sym)) (mem : List Write) (S : SState)
    (st : MachineData) : Prop where
  hm : Match env S st
  rsp : rspOf st = env.base 0 + BitVec.ofInt 64 rsp
  rdi : s = true → reg st .rdi = env.base 1
  ks : ∀ r ∈ ks, reg st r = env.regs r
  vr : ∀ p ∈ vr, VecOk env p.2 (st.zmms.get512 p.1)
  rv : ∀ p ∈ rv, reg st p.1 = p.2.eval env
  mem : S.mem = mem

/-! ## Terms -/

/-- The cell, the low half of RSI. -/
def cS : Sym := .un .trunc .W32 (.reg .rsi)
/-- `Fold`'s multiplier. -/
def kS : Sym := .lit 11400714819323198485
/-- The cell's hash: the halves of the product xored. -/
def hashS : Sym := .bin .xor .W64 (.bin .mulhi .W64 kS cS) (.bin .mul .W64 kS cS)
/-- Its `h2`, the low half's top 7 bits. -/
def h2S : Sym := .bin .shr .W64 (.bin .mul .W64 kS cS) (.lit 57)
/-- XMM3 after `vpbroadcastb`. -/
def h2L : List Sym := mkLanes 2 fun _ ↦ rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S))

/-- A flag as a byte. -/
def flagS (b : SBool) : Sym := .ite b (.lit 1) (.lit 0)

/-- `next.0 ≤ c`, `c < next.1`. -/
def nxLe : SBool := .or (.cmp .ult .W32 (.load 1 240 4) (.reg .rsi)) (.cmp .eq .W32 (.load 1 240 4) (.reg .rsi))
def nxLt : SBool := .cmp .ult .W32 (.reg .rsi) (.load 1 244 4)

/-- BPL: `c` in the next segment's first frame. -/
def bpS : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .rbp) (flagS nxLt))
    (.bin .and .W8 (.bin .merge .W8 (.reg .rbp) (flagS nxLt)) (.bin .merge .W8 (.reg .rax) (flagS nxLe)))

/-- `parLo ≤ c`, `low ≤ c`. -/
def plLe : SBool := (SBool.cmp .ult .W32 (.reg .rsi) (.load 1 256 4)).not
def loLe : SBool := (SBool.cmp .ult .W32 (.reg .rsi) (.lit 65536)).not

/-- `parLo ≤ c` and `low ≤ c`. -/
def r12a : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .r12) (flagS plLe))
    (.bin .and .W8 (.bin .merge .W8 (.reg .r12) (flagS plLe)) (.bin .merge .W8 (.reg .rcx) (flagS loLe)))

/-- R12B: `c` foreign. -/
def foS : Sym :=
  .bin .merge .W8 r12a (.bin .and .W8 r12a
    (.bin .merge .W8 (.un .trunc .W32 bpS) (.un .not .W8 (.un .trunc .W32 bpS))))

/-- No room is left to grow into; there are no seeds. -/
def zRoom : SBool := .cmp .eq .W64 (.load 1 136 8) (.lit 0)
def zSeeds : SBool := .cmp .eq .W64 (.load 1 112 8) (.lit 0)

/-- `c` in the next segment's first frame or foreign, tested. -/
def zFlags : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rbp) (.bin .or .W8 (.reg .rbp) (.reg .r12)))
    (.lit 1)) (.lit 0)

/-- `c`'s page, and its bound. -/
def pageS : Sym := .bin .shr .W32 cS (.lit 16)
def zPage : SBool := (SBool.cmp .ult .W64 pageS (.reg .r13)).not

/-- `c`'s cell in its page. -/
def pcellS : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rbx)) (.lit 5))

/-- The registers the body keeps from the entry on. -/
def bodyK : List Reg64 := [.rbx, .rsi, .rbp, .r11, .r12, .r13, .r14, .r15]

/-- Those the page's lookup keeps. -/
def pageK : List Reg64 := [.rbx, .rsi, .r11, .r13, .r14, .r15]

/-- The frame's words the exit restores. -/
def saves : List (Nat × Reg64) :=
  [(128, .rbx), (136, .r12), (144, .r13), (152, .r14), (160, .r15), (168, .rbp)]

/-- The cell at region 2 in the frame's `24..48`. -/
def cellW : List Write := [⟨0, 32, 8, .load 2 8 8⟩, ⟨0, 24, 8, .load 2 0 8⟩, ⟨0, 40, 8, .load 2 16 8⟩]

/-- The low bit of the slot's old byte: one for `EMPTY`, zero for `DELETED`. -/
def lowBit : Sym :=
  .un (.zext .W8) .W32 (.bin .merge .W8 (.reg .r8) (.bin .and .W8 (.reg .r8) (.lit 1)))

/-! ## The leaves -/

def entryE : List Exp :=
  [⟨[], .at 37, ok true 8 [.rsi] [(.mm0, onesL), (.mm3, h2L)]
    [(.rax, .load 1 120 8), (.rcx, .load 1 128 8), (.rdx, .lit 0), (.rbx, cS), (.r8, hashS),
      (.r15, hashS), (.r14, h2S), (.r11, .load 1 72 8), (.r13, .load 1 80 8), (.rbp, bpS),
      (.r12, foS)]
    (⟨1, 264, 1, .bin .or .W8 (.load 1 264 1) foS⟩ :: saves.map fun q ↦ ⟨0, q.1, 8, .reg q.2⟩)⟩]

/-- The leaf to the seeds' probe. -/
def seedsR : List (Reg64 × Sym) :=
  [(.rax, .load 1 88 8), (.rcx, .load 1 96 8), (.rdx, .lit 0), (.r8, .reg .r15)]

def missE : List Exp :=
  [⟨[(zRoom, true)], .at 117, ok true 8 bodyK [(.mm3, xL .mm3)] [] []⟩,
   ⟨[(zSeeds, true), (zRoom, false)], .at 133, ok true 8 bodyK [(.mm3, xL .mm3)] [] []⟩,
   ⟨[(zSeeds, false), (zRoom, false)], .at 81,
    ok true 8 bodyK [(.mm3, xL .mm3), (.mm0, onesL)] seedsR []⟩]

def rehashE : List Exp :=
  [⟨[], .call overRehashLabel 127, ok false 0 [.rbx, .rbp, .r12, .r13, .r14, .r15] []
    [(.rdi, .ptr 1 120)]
    [⟨0, 0, 8, .retAddr⟩, ⟨0, 112, 8, .vreg .mm3 1⟩, ⟨0, 104, 8, .vreg .mm3 0⟩, ⟨0, 56, 8, .reg .r11⟩,
      ⟨0, 20, 4, cS⟩, ⟨0, 64, 8, .ptr 1 0⟩]⟩]

/-- XMM3 and the registers restored after the rehash. -/
def backV : List (RegMm × List Sym) := [(.mm3, [.load 0 104 8, .load 0 112 8])]
def backR : List (Reg64 × Sym) := [(.rsi, .load 0 20 4), (.r11, .load 0 56 8)]

def backE : List Exp :=
  [⟨[(zSeeds.not, true)], .at 81, ok true 8 [.rbx, .rbp, .r12, .r13, .r14, .r15] ((.mm0, onesL) :: backV)
    (backR ++ seedsR) []⟩,
   ⟨[(zSeeds.not, false)], .at 133, ok true 8 [.rbx, .rbp, .r12, .r13, .r14, .r15] backV backR []⟩]

def seedE : List Exp :=
  [⟨[], .at 158, ok true 8 [.rsi, .r14, .r15] [(.mm0, [.load 2 24 8])] [] cellW⟩]

def noSeedE : List Exp :=
  [⟨[(zFlags, true)], .at 141, ok true 8 pageK [] [] []⟩,
   ⟨[(zFlags, false)], .at 158, ok true 8 [.rsi, .r14, .r15] [(.mm0, [.lit 0, .lit 0])] []
    [⟨0, 40, 8, .lit 0⟩, ⟨0, 32, 8, .lit 0⟩, ⟨0, 24, 8, .lit 0⟩]⟩]

def pageTE : List Exp :=
  [⟨[(zPage, true)], .at 150, ok true 8 pageK [] [] []⟩,
   ⟨[(zPage, false)], .at 146, ok true 8 pageK [] [(.rcx, pageS)] []⟩]

def pagePtrE : List Exp := [⟨[], .at 152, ok true 8 pageK [] [(.rax, pcellS)] []⟩]

def staticE : List Exp := [⟨[], .at 152, ok true 8 pageK [] [(.rax, .label unwrittenLabel)] []⟩]

def cellE : List Exp :=
  [⟨[], .at 158, ok true 8 [.rsi, .r14, .r15] [(.mm0, [.load 2 24 8])] [] cellW⟩]

/-- The new `Over`'s cell, from the frame's `24` to its `80`. -/
def copyW : List Write := [⟨0, 88, 8, .load 0 32 8⟩, ⟨0, 80, 8, .load 0 24 8⟩, ⟨0, 96, 8, .load 0 40 8⟩]

def slot0E : List Exp :=
  [⟨[(zS, true)], .at 213, ok true 8 [.rsi, .r14] [(.mm0, xL .mm0)]
    [(.rax, maskS), (.rcx, ctrlS), (.r8, .lit 16), (.r15, .bin .and .W64 (.reg .r15) maskS)] copyW⟩,
   ⟨[(zS, false)], .at 174, ok true 8 [.rsi, .r14] [(.mm0, xL .mm0)]
    [(.rax, maskS), (.rcx, ctrlS), (.rdx, slotIdx (.bin .and .W64 (.reg .r15) maskS) maskS)] copyW⟩]

def slotE : List Exp :=
  [⟨[], .at 181, ok true 8 [.rax, .rcx, .rdx, .rsi, .r8, .r14] [(.mm0, xL .mm0)]
    [(.r9, .bin .and .W64 (.bin .add .W64 (.reg .rdx) (.lit 18446744073709551600)) (.reg .rax))]
    [⟨2, 0, 1, .un .trunc .W8 (.reg .r14)⟩]⟩]

def mirrorE : List Exp :=
  [⟨[], .at 201, ok true 8 [] [] [(.rax, .bin .add .W64 (.reg .rcx) slotOff)]
    [⟨1, 144, 8, .bin .sub .W64 (.load 1 144 8) (.load 4 8 8)⟩,
     ⟨1, 136, 8, .bin .sub .W64 (.load 1 136 8) lowBit⟩,
     ⟨3, 44, 4, .lit 0⟩, ⟨3, 40, 4, .un .trunc .W32 (.vreg .mm0 0)⟩, ⟨3, 32, 8, .vreg .mm0 0⟩,
     ⟨3, 24, 8, .load 0 96 8⟩, ⟨3, 16, 8, .load 0 88 8⟩, ⟨3, 12, 8, .load 0 84 8⟩,
     ⟨3, 4, 8, .load 0 76 8⟩, ⟨3, 0, 4, cS⟩, ⟨2, 0, 1, .un .trunc .W8 (.reg .r14)⟩]⟩]

def exitE : List Exp :=
  [⟨[], .ret (.load 0 176 8), ok false 184 [] []
    ((.rax, .bin .add .W64 (.lit 18446744073709551576) (.reg .rax)) ::
      saves.map fun q ↦ (q.2, .load 0 q.1 8)) []⟩]

end

public section

/-! ## The walks have them -/

set_option Elab.async false

/-- The body's walk from cut `i`. -/
@[expose] def wk (i : Nat) (S : SState) : Option (List Leaf) := run code (jumpTable code) cuts i S

theorem walk_entry : chk (wk 0 entryS) entryE = true := by decide +kernel
theorem walk_miss : chk (wk 70 segS) missE = true := by decide +kernel
theorem walk_rehash : chk (wk 117 segS) rehashE = true := by decide +kernel
theorem walk_back : chk (wk 127 backS) backE = true := by decide +kernel
theorem walk_seed : chk (wk 109 seedS) seedE = true := by decide +kernel
theorem walk_noSeed : chk (wk 133 segS) noSeedE = true := by decide +kernel
theorem walk_pageT : chk (wk 141 segS) pageTE = true := by decide +kernel
theorem walk_pagePtr : chk (wk 146 pagePtrS) pagePtrE = true := by decide +kernel
theorem walk_static : chk (wk 150 staticS) staticE = true := by decide +kernel
theorem walk_cell : chk (wk 152 cellS) cellE = true := by decide +kernel
theorem walk_slot0 : chk (wk 158 slot0S) slot0E = true := by decide +kernel
theorem walk_slot : chk (wk 177 slotS) slotE = true := by decide +kernel
theorem walk_mirror : chk (wk 181 mirrorS) mirrorE = true := by decide +kernel
theorem walk_exit : chk (wk 201 exitS) exitE = true := by decide +kernel

/-! ## Running one -/

/-- **A leaf whose state passes `ok`.** -/
theorem OkAt.of [Kraken.Labels] {st : MachineData} {env : Env} {s : Bool} {rsp : Int} {ks : List Reg64}
    {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {mem : List Write} {S : SState}
    (hm : Match env S st) (h : ok s rsp ks vr rv mem S = true) : OkAt env s rsp ks vr rv mem S st := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨hm, hm.regs .rsp _ h1, fun hs ↦ ?_, fun r hr ↦ hm.regs r _ (h3 r hr),
    fun p hp ↦ hm.vregs p.1 _ (h4 p hp), fun p hp ↦ hm.regs p.1 _ (h5 p hp), h6⟩
  have := h2.resolve_left (by rw [hs]; decide)
  refine (hm.regs .rdi _ this).trans ?_
  show env.base 1 + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A vector register kept as its atom keeps its lanes. -/
theorem lanes_of_xL [Kraken.Labels] {env : Env} {r : RegMm} {z : BitVec 512} (h : VecOk env (xL r) z) :
    ∀ j < 8, lane64 z j = lane64 (env.zmms r) j := by
  intro j hj
  rw [h j (by omega)]
  simp [vlaneAt, xL, mkLanes, hj, Sym.eval]

/-- A property of the expected leaves is one of the leaves. -/
theorem allOf_of_chkL {P : Leaf → Prop} : ∀ {lv : List Leaf} {es : List Exp}, chkL lv es = true →
    AllOf (fun e ↦ ∀ S, e.ok S = true → P ⟨e.conds, S, e.stop⟩) es → AllOf P lv
  | [], [], _, _ => trivial
  | ⟨c, S, p⟩ :: lv, e :: es, h, hP => by
    simp only [chkL, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1 h2
    exact ⟨hP.1 S h3, allOf_of_chkL h4 hP.2⟩
  | [], _ :: _, h, _ => by simp [chkL] at h
  | _ :: _, [], h, _ => by simp [chkL] at h

theorem allOf_mono' {α : Type} {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    ∀ {l : List α}, AllOf P l → AllOf Q l
  | [], _ => trivial
  | _ :: _, hl => ⟨h _ hl.1, allOf_mono' h hl.2⟩

/-- **A walk whose leaves are the expected ones** under the run `E`, the continuation given for each. -/
theorem walk_exp [Host] {E : ProverAsm.Runtime.RunCfg} (hE : E.Ok) {k : Nat} {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {es : List Exp}
    (hw : chk (wk i S) es = true) (hwf : env.WFRo) (hin : OIn E env)
    (hret : AllOf (fun e ↦ e.stop.RetOk env k) es) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun e ↦ ∀ S, e.ok S = true → ∀ st', Match env S st'.data →
      CondsOk env e.conds → e.stop.Ok env k st' → Eventually E.tr R st') es)
    (hd : env.mem0 = st.data.dmem := by rfl) :
    Eventually E.tr R st := by
  unfold chk at hw
  split at hw
  · rename_i lv hlv
    refine walk_in hE hp hlv hwf hin (allOf_of_chkL hw ?_) hpc hm (allOf_of_chkL hw ?_) hd
    · exact allOf_mono' (fun e h _ _ ↦ h) hret
    · exact allOf_mono' (fun e h S hS st' ⟨h1, h2, h3⟩ ↦ h S hS st' h1 h2 h3) cont
  · cases hw

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
