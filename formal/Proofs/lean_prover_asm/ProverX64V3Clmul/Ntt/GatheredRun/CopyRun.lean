module

public import ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.StreamCopy
public import ProverAsm.Runtime.X64.ClaimConf
public import ProverAsm.Witness.X64.Tramp.Stream
public import ProverAsm.Runtime.X64.CallRule
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.CopyWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: its two copies with `memcpy`

`copy_rows` runs a copy from its first row to the end of the block (976). The lines and their places are those of a
streamed copy (`Lines`, `lineDst`). A copy with `memcpy` also writes its frame's slots and the callee's stack:
`CopyMem` has these bytes, and `Drained` is `Moved` up to them.

- `CopyEnv`: where a copy works. The frame starts at `b`, `memcpy` has `S` bytes below it, and both are in the claim's
  stack `Stk`, which no line and no source byte is in.
- `copy_line`: one line, with its call. `copy_lines`: the 8 lines of a row. `copy_row`: one row.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- **What a copy with `memcpy` writes besides the lines**: the callee's `S` bytes of stack and its return address, and
seven slots of the frame at `b`. -/
def CopyMem (b : BitVec 64) (S : Nat) (q : BitVec 64) : Prop :=
  InRange (b - BitVec.ofNat 64 S) (S + 8) q ∨
    ∃ o ∈ [24, 40, 48, 96, 120, 128, 136], InRange (b + BitVec.ofNat 64 o) 8 q

/-- **The first `c` lines are copied**, from the memory `d0` to `d`, up to the bytes `W`. -/
structure Drained (d0 d : DataMem) (dst : Nat → BitVec 64) (s : BitVec 64) (c : Nat) (W : BitVec 64 → Prop) :
    Prop where
  done : ∀ c' < c, ∀ j < 64, d.get? (dst c' + BitVec.ofNat 64 j) = d0.get? (s + BitVec.ofNat 64 (64 * c' + j))
  same : SameOutside d0 d fun q => (∃ c' < c, InRange (dst c') 64 q) ∨ W q
  kept : Kept d0 d

/-- **After the write-back of a block**, at the block loop's step (976). -/
structure BlockOut [Host] (k : Nat) (d0 : DataMem) (dst : Nat → BitVec 64) (s pass sp : BitVec 64) (R : Nat)
    (W : BitVec 64 → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 976)
  rsp : rspOf st.data = sp
  r15 : reg st.data .r15 = pass
  df : st.data.df = false
  mem : Drained d0 st.data.dmem dst s (8 * R) W

/-- **Where a copy with `memcpy` works**, from the memory `d0`. -/
structure CopyEnv [Kraken.Labels] (d0 : DataMem) (dst : Nat → BitVec 64) (s pass b : BitVec 64) (R J S : Nat)
    (Stk Rd Wr : BitVec 64 → Prop) : Prop where
  lines : Lines d0 dst s pass (8 * R) J Stk Rd Wr
  src : ∀ q, InRange s (64 * (8 * R)) q ∨ InRange pass 193 q → ¬ Stk q
  low : S ≤ b.toNat
  high : b.toNat + 520 ≤ 2 ^ 64
  al : b.toNat % 16 = 8
  stk : ∀ q, InRange (b - BitVec.ofNat 64 S) (S + 520) q → Stk q
  smap : Mapped d0 (b - BitVec.ofNat 64 S) (S + 520)
  sacc : ∀ q, Stk q → Rd q ∧ Wr q
  got : WordAt d0 (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat
  gnw : NoWrap (gotAddr "memcpy") 8
  goff : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ Stk q ∧ ∀ c < 8 * R, ¬ InRange (dst c) 64 q
  gacc : ∀ q, InRange (gotAddr "memcpy") 8 q → Rd q

/-- **At line `q` of row `i`**, its row's frame as in the memory `f`. -/
structure CLine (c : Copy) (d0 f : DataMem) (dst : Nat → BitVec 64) (s base b : BitVec 64) (I J S i q : Nat)
    (m : MachineData) : Prop where
  rsp : reg m .rsp = b + 8#64
  dR : reg m c.dR = base + BitVec.ofNat 64 (8 * (i * I)) + BitVec.ofNat 64 (8 * (q * J))
  sR : reg m c.sR = s + BitVec.ofNat 64 (64 * (8 * i + q))
  rbp : reg m .rbp = BitVec.ofNat 64 (8 * J)
  r12 : reg m .r12 = 8#64
  r14 : reg m .r14 = 64#64
  r15 : reg m .r15 = BitVec.ofNat 64 (8 * (8 - q))
  df : m.df = false
  frame : ∀ o, 8 ≤ o → o < 520 → m.dmem.get? (b + BitVec.ofNat 64 o) = f.get? (b + BitVec.ofNat 64 o)
  mem : Drained d0 m.dmem dst s (8 * i + q) (CopyMem b S)

/-- The frame's words that a copy's rows read, by offset. -/
def copyWords (c : Copy) (pass : BitVec 64) (I : Nat) : List (Nat × BitVec 64) :=
  [(32, pass), (120, 512#64), (128, 64#64), (c.oW, 64#64), (c.oI, BitVec.ofNat 64 (8 * I))]

/-- **At row `i` of `R`.** -/
structure CRow (c : Copy) (d0 : DataMem) (dst : Nat → BitVec 64) (s pass base b : BitVec 64) (R I J S i : Nat)
    (m : MachineData) : Prop where
  rsp : reg m .rsp = b + 8#64
  dR : reg m c.dR = base + BitVec.ofNat 64 (8 * (i * I))
  sR : reg m c.sR = s + BitVec.ofNat 64 (64 * (8 * i))
  lR : reg m c.lR = BitVec.ofNat 64 (64 * (R - i))
  rbp : reg m .rbp = BitVec.ofNat 64 (8 * J)
  r12 : reg m .r12 = 8#64
  r14 : reg m .r14 = 64#64
  df : m.df = false
  words : ∀ w ∈ copyWords c pass I, WordAt m.dmem (b + BitVec.ofNat 64 w.1) 8 w.2.toNat
  mem : Drained d0 m.dmem dst s (8 * i) (CopyMem b S)

/-- The environment of the head of a row: the frame. -/
def envHC (b : BitVec 64) (d : MachineData) : Env := { Env.ofMachine d [(b, 520)] with roRegions := [] }

/-- The environment of a line: the frame, and the GOT slot of `memcpy`. -/
def envLC [Kraken.Labels] (b : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(b, 520), (gotAddr "memcpy", 8)] (ret := ret) with roRegions := [1] }

end

public section

variable {d0 : DataMem} {dst : Nat → BitVec 64} {s pass base b : BitVec 64} {R I J S : Nat}
  {Stk Rd Wr : BitVec 64 → Prop}

/-! ## The bytes of a copy -/

/-- A streamed copy is a write-back too. -/
theorem Streamed.out [Host] {k : Nat} {sp : BitVec 64} {st : MachineState} (h : Streamed k d0 dst s pass sp R st)
    (W : BitVec 64 → Prop) : BlockOut k d0 dst s pass sp R W st :=
  ⟨h.pc, h.rsp, h.r15, h.df, h.mem.done, h.mem.same.mono fun _ hq => .inl hq, h.mem.kept⟩

/-- An address of the frame, from the start of the callee's stack. -/
theorem frame_shift (b : BitVec 64) (S o : Nat) :
    b + BitVec.ofNat 64 o = b - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + o) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The frame's byte `o` is on the stack. -/
theorem stk_frame (b : BitVec 64) (S : Nat) {o : Nat} (ho : o < 520) :
    InRange (b - BitVec.ofNat 64 S) (S + 520) (b + BitVec.ofNat 64 o) := by
  rw [frame_shift b S o]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-- The frame is on the stack. -/
theorem CopyEnv.frame_stk [Kraken.Labels] (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {q : BitVec 64}
    (hq : InRange b 520 q) : Stk q := by
  rw [← BarFix.at_off b q]
  exact E.stk _ (stk_frame b S hq)

theorem call_in {q : BitVec 64} (h : InRange (b - BitVec.ofNat 64 S) (S + 8) q) :
    InRange (b - BitVec.ofNat 64 S) (S + 520) q := by
  unfold InRange at *
  omega

/-- The frame's byte `o` in the bytes from `o'`. -/
theorem frame_iff (hb : b.toNat + 520 ≤ 2 ^ 64) {o o' n : Nat} (ho : o < 520) (hn : o' + n ≤ 520) (h0 : 0 < n) :
    InRange (b + BitVec.ofNat 64 o') n (b + BitVec.ofNat 64 o) ↔ o' ≤ o ∧ o < o' + n := by
  have e := NativeRustcX64.Sym.toNat_add_ofNat b o (by omega)
  have e' := NativeRustcX64.Sym.toNat_add_ofNat b o' (by omega)
  rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e']
  omega

/-- The frame's byte `o`, from 8 on, is neither the callee's nor its return address. -/
theorem CopyEnv.above [Kraken.Labels] (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {o : Nat} (h8 : 8 ≤ o)
    (ho : o < 520) : ¬ InRange (b - BitVec.ofNat 64 S) (S + 8) (b + BitVec.ofNat 64 o) := by
  have h1 := E.low
  have h2 := E.high
  have e := NativeRustcX64.Sym.toNat_add_ofNat b o (by omega)
  have e' := ProverAsm.Commit.X64.toNat_sub_ofNat h1
  rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e']
  omega

/-- What a copy writes besides the lines is on the stack. -/
theorem CopyEnv.mem_stk [Kraken.Labels] (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {q : BitVec 64}
    (h : CopyMem b S q) : Stk q := by
  rcases h with h | ⟨o, ho, h⟩
  · exact E.stk q (call_in h)
  · have ho' : o + 8 ≤ 520 := (by decide : ∀ o ∈ [24, 40, 48, 96, 120, 128, 136], o + 8 ≤ 520) o ho
    have h8 : (q - (b + BitVec.ofNat 64 o)).toNat < 8 := h
    rw [← BarFix.at_off (b + BitVec.ofNat 64 o) q, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact E.stk _ (stk_frame b S (by omega))

/-- A byte that a copy reads is as at the start: no line and no byte of the stack holds it. -/
theorem Drained.off [Kraken.Labels] (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {d : DataMem} {c : Nat}
    (h : Drained d0 d dst s c (CopyMem b S)) (hc : c ≤ 8 * R) {q : BitVec 64}
    (hq : InRange s (64 * (8 * R)) q ∨ InRange (gotAddr "memcpy") 8 q) : d.get? q = d0.get? q :=
  h.same q fun h' => by
    rcases h' with ⟨c', hc', hin⟩ | hw
    · exact hq.elim (E.lines.apart c' (by omega) q hin).1 fun hg => (E.goff q hg).2 c' (by omega) hin
    · exact hq.elim (fun hq => E.src q (.inl hq) (E.mem_stk hw)) fun hg => (E.goff q hg).1 (E.mem_stk hw)

/-- **One line more.** -/
theorem Drained.next [Kraken.Labels] (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {d d' : DataMem} {c : Nat}
    (hc : c < 8 * R) (h : Drained d0 d dst s c (CopyMem b S))
    (hb : ∀ j < 64, d'.get? (dst c + BitVec.ofNat 64 j) = d.get? (s + BitVec.ofNat 64 (64 * c + j)))
    (hs : SameOutside d d' fun q => InRange (dst c) 64 q ∨ CopyMem b S q) (hk : Kept d d') :
    Drained d0 d' dst s (c + 1) (CopyMem b S) := by
  refine ⟨fun c' hc' j hj => ?_, fun q hq => ?_, fun q hq => hk q (h.kept q hq)⟩
  · by_cases e : c' = c
    · subst e
      exact (hb j hj).trans (h.off E (Nat.le_of_lt hc) (.inl (ProverAsm.Runtime.inRange_ofLt (by omega))))
    · have hin : InRange (dst c') 64 (dst c' + BitVec.ofNat 64 j) := ProverAsm.Runtime.inRange_ofLt hj
      refine (hs _ fun h' => ?_).trans (h.done c' (by omega) j hj)
      rcases h' with h' | h'
      · exact E.lines.sep c hc c' (by omega) e _ hin h'
      · exact (E.lines.apart c' (by omega) _ hin).2.2 (E.mem_stk h')
  · refine (hs q fun h' => hq ?_).trans (h.same q fun h' => hq ?_)
    · exact h'.elim (fun h' => .inl ⟨c, Nat.lt_succ_self c, h'⟩) .inr
    · exact h'.elim (fun ⟨c', hc', h'⟩ => .inl ⟨c', Nat.lt_succ_of_lt hc', h'⟩) .inr

/-- Writes to the copy's own slots change nothing of what is copied. -/
theorem Drained.slots [Kraken.Labels] (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {d d' : DataMem} {c : Nat}
    (hc : c ≤ 8 * R) (h : Drained d0 d dst s c (CopyMem b S)) (hs : SameOutside d d' (CopyMem b S)) (hk : Kept d d') :
    Drained d0 d' dst s c (CopyMem b S) :=
  ⟨fun c' hc' j hj => (hs _ fun h' => (E.lines.apart c' (by omega) _ (ProverAsm.Runtime.inRange_ofLt hj)).2.2
      (E.mem_stk h')).trans (h.done c' hc' j hj),
    fun q hq => (hs q fun h' => hq (.inr h')).trans (h.same q hq), fun q hq => hk q (h.kept q hq)⟩

/-! ## The words left -/

/-- `m` words less. -/
theorem sub_step {m R i : Nat} (hi : i < R) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (m * (R - i))) (BitVec.ofNat 64 m) =
      BitVec.ofNat 64 (m * (R - (i + 1))) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  change BitVec.ofNat 64 (m * (R - i)) - BitVec.ofNat 64 m = _
  have e : m * (R - i) = m * (R - (i + 1)) + m := by
    rw [show R - i = R - (i + 1) + 1 by omega, Nat.mul_succ]
  rw [e, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- `m` words are at most the `m` by `n` words left if `n` is not 0. -/
theorem le_test {m n : Nat} (hm : 0 < m) (hm' : m < 2 ^ 64) (hn : m * n < 2 ^ 64) {x y : BitVec 64}
    (hx : x = BitVec.ofNat 64 m) (hy : y = BitVec.ofNat 64 (m * n)) :
    ((low .W64 x).ult (low .W64 y) || low .W64 x == low .W64 y) = true ↔ 0 < n := by
  rw [low_W64, low_W64, hx, hy, Bool.or_eq_true, beq_iff_eq]
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [Nat.mul_zero]
    refine ⟨fun h => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    rcases h with h | h
    · exact absurd (of_decide_eq_true h) (Nat.not_lt_zero _)
    · have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
  · have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m h
    refine ⟨fun _ => h, fun _ => ?_⟩
    rcases Nat.lt_or_eq_of_le h1 with h2 | h2
    · refine .inl (decide_eq_true ?_)
      show (BitVec.ofNat 64 m).toNat < (BitVec.ofNat 64 (m * n)).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
      exact h2
    · exact .inr (congrArg (BitVec.ofNat 64) h2)

/-! ## The runs -/

section
variable [Host] {k : Nat} {c : Copy} {rt : Runtime} {f : DataMem} {st : MachineState}

omit [Host] in
/-- The registers that a copy uses for its own are saved over a call, and are none of the loop's others. -/
theorem copy_regs (hc : c = copyA ∨ c = copyB) :
    (calleeSaved c.dR = true ∧ calleeSaved c.sR = true) ∧
      ([Reg64.rsp, .rdi, .rsi, .rdx, .r15].contains c.dR = false ∧
        [Reg64.rsp, .rdi, .rsi, .rdx, .r15].contains c.sR = false) ∧
      ([Reg64.rsp, .r15].contains c.dR = false ∧ [Reg64.rsp, .r15].contains c.sR = false ∧
        [Reg64.rsp, .r15].contains c.lR = false) ∧
      ([c.dR, c.sR].contains .rsp = false ∧ [c.dR, c.sR].contains .rbp = false ∧
        [c.dR, c.sR].contains .r12 = false ∧ [c.dR, c.sR].contains .r14 = false ∧
        [c.dR, c.sR].contains .r15 = false) ∧
      ([Reg64.rsp, .r15, c.lR, c.dR, c.sR, .rdi, .r8, .r11].contains .rbp = false ∧
        [Reg64.rsp, .r15, c.lR, c.dR, c.sR, .rdi, .r8, .r11].contains .r12 = false ∧
        [Reg64.rsp, .r15, c.lR, c.dR, c.sR, .rdi, .r8, .r11].contains .r14 = false) := by
  rcases hc with rfl | rfl <;> decide

/-- **One line**, with its call of `memcpy`: then the next line, or the row's end. -/
theorem copy_line (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : CopyCode c) (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) {i q : Nat} (hi : i < R) (hq : q < 8)
    (hpc : st.pc = Host.addrOf (k + c.line)) (A : CLine c d0 f (lineDst base I J) s base b I J S i q st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s' =>
      CLine c d0 f (lineDst base I J) s base b I J S i (q + 1) s'.data ∧
        (q + 1 < 8 → s'.pc = Host.addrOf (k + c.line)) ∧ (q + 1 = 8 → s'.pc = Host.addrOf (k + c.done))) st := by
  obtain ⟨⟨sv1, sv2⟩, ⟨n1, n2⟩, -, ⟨t1, t2, t3, t4, t5⟩, -⟩ := copy_regs C.either
  obtain ⟨S1, hw, hS1⟩ := C.call
  obtain ⟨S2, hw2, hS2⟩ := C.back
  simp only [callOkC, Bool.and_eq_true] at hS1
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, gk⟩, gw⟩, gm⟩ := hS1
  simp only [retOkC, Bool.and_eq_true] at hS2
  obtain ⟨⟨⟨r1, r2⟩, rk⟩, gz⟩ := hS2
  have h1 := E.low
  have h2 := E.high
  have hln : 8 * i + q < 8 * R := by omega
  have hsn : s.toNat + 64 * (8 * R) ≤ 2 ^ 64 := E.lines.snw
  have hd : lineDst base I J (8 * i + q) =
      base + BitVec.ofNat 64 (8 * (i * I)) + BitVec.ofNat 64 (8 * (q * J)) := lineDst_row base I J i hq
  -- the frame and the GOT slot
  have hfm : Mapped st.data.dmem b 520 := fun j hj => A.mem.kept _ (by
    rw [frame_shift b S j]
    exact E.smap _ (by omega))
  have hgw : WordAt st.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat :=
    E.got.of_agree fun j hj => A.mem.off E (Nat.le_of_lt hln) (.inr (ProverAsm.Runtime.inRange_ofLt hj))
  have hwf : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).WFRo := by
    refine Env.wf_of_ro ⟨⟨hfm, h2⟩, ⟨hgw.1, E.gnw⟩, trivial⟩ fun r r' x x' m m' hr hne e1 e2 => ?_
    have h3 : r < 2 := (List.getElem?_eq_some_iff.mp e1).1
    have h3' : r' < 2 := (List.getElem?_eq_some_iff.mp e2).1
    rcases (show r = 1 ∨ (r = 0 ∧ r' = 1) by omega) with rfl | ⟨rfl, rfl⟩
    · exact absurd List.mem_cons_self hr
    · cases e1
      cases e2
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin => ?_
      refine (E.goff _ (ProverAsm.Runtime.inRange_ofLt hj)).1 (E.stk _ ?_)
      have hlt : (gotAddr "memcpy" + BitVec.ofNat 64 j - b).toNat < 520 := hin
      rw [← BarFix.at_off b (gotAddr "memcpy" + BitVec.ofNat 64 j)]
      exact stk_frame b S hlt
  have hm0 : Match (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec) sLineC st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨A.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hgot : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    have e : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 1 0 8 =
        BitVec.ofNat 64 (Kraken.label! "memcpy").toBitVec.toNat := ProverX64V3Clmul.Trace.eval_load (by
      show WordAt st.data.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 _
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hgw)
    rw [e]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  have stkF : ∀ j < 520, Rd (b + BitVec.ofNat 64 j) ∧ Wr (b + BitVec.ofNat 64 j) := fun j hj =>
    E.sacc _ (E.stk _ (stk_frame b S hj))
  -- to the call
  refine (toRun (walk_thenAcc (Rd := Rd) (Wr := Wr) (R := fun s1 =>
    Match (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec) S1 s1.data ∧ s1.pc = Kraken.label! "memcpy" ∧
      retOf s1.data = Host.addrOf (k + c.ret)) hk hw hwf ⟨rfl, trivial⟩ (fun r x m hb j hj => ?_)
    (fun r x m hb hr j hj => ?_) hpc hm0 ⟨?_, trivial⟩)).bindR ?_
  · rcases r with _ | _ | r
    · cases hb
      exact (stkF j hj).1
    · cases hb
      exact E.gacc _ (ProverAsm.Runtime.inRange_ofLt hj)
    · simp [envLC, Env.ofMachine] at hb
  · rcases r with _ | _ | r
    · cases hb
      exact (stkF j hj).2
    · exact absurd List.mem_cons_self hr
    · simp [envLC, Env.ofMachine] at hb
  · rintro s1 ⟨hm, -, hp⟩
    refine .done _ ⟨hm, ?_, hp.2⟩
    have e : s1.pc = Int64.ofBitVec ((envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).load 1 0 8) := hp.1
    rw [e, hgot]
    exact Int64.ofBitVec_toBitVec _
  rintro s1 ⟨hm, hpc1, hret⟩
  have keep : ∀ r, [Reg64.rsp, .rdi, .rsi, .rdx, .r15].contains r = false → reg s1.data r = reg st.data r := fun r hr =>
    hm.regs r _ (keepsRegs_get gk hr)
  have hsp : rspOf s1.data = b :=
    (hm.regs .rsp _ (of_decide_eq_true g1)).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  have hdi : reg s1.data .rdi = lineDst base I J (8 * i + q) :=
    (hm.regs .rdi _ (of_decide_eq_true g2)).trans (A.dR.trans hd.symm)
  have hsi : reg s1.data .rsi = s + BitVec.ofNat 64 (64 * (8 * i + q)) :=
    (hm.regs .rsi _ (of_decide_eq_true g3)).trans A.sR
  have hdx : (reg s1.data .rdx).toNat = 64 :=
    congrArg BitVec.toNat ((hm.regs .rdx _ (of_decide_eq_true g4)).trans A.r14)
  have h15 : reg s1.data .r15 = BitVec.ofNat 64 (8 * (8 - (q + 1))) := by
    refine (hm.regs .r15 _ (of_decide_eq_true g5)).trans ?_
    show BinOp.apply .sub .W64 (reg st.data .r15) (reg st.data .r12) = _
    rw [A.r15, A.r12]
    exact sub_step hq
  have hk1 : Kept st.data.dmem s1.data.dmem := hm.kept_ro hwf
  -- the walk writes the return address only
  have e1 : SameOutside st.data.dmem s1.data.dmem (InRange (b - BitVec.ofNat 64 S) (S + 8)) := fun p hp => by
    have hb0 : (envLC b st.data (Host.addrOf (k + c.ret)).toBitVec).regions[0]? = some (b, 520) := rfl
    by_cases hin : InRange b 520 p
    · rw [← BarFix.at_off b p] at hp ⊢
      refine keep_byte hm hb0 gm hin ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab rfl ⟨-, h8⟩
      have h8 : (p - b).toNat < 8 := h8
      refine hp ?_
      rw [frame_shift b S]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr x n hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb
      cases hb
      exact hin hin'
  -- the callee's stack
  have stkS : ∀ p, scratchRet s1.data S p → InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp => by
    unfold scratchRet at hp
    rwa [hsp] at hp
  have hsok : StackOk s1.data S := by
    refine ⟨by rw [hsp]; exact h1, by rw [hsp]; omega, fun j hj => hk1 _ (A.mem.kept _ ?_)⟩
    rw [hsp]
    exact E.smap j (by omega)
  -- the line's bytes, in the window and in the group
  have lin : ∀ j < 64, InRange (lineDst base I J (8 * i + q)) 64
      (lineDst base I J (8 * i + q) + BitVec.ofNat 64 j) := fun j hj => ProverAsm.Runtime.inRange_ofLt hj
  have sin : ∀ j < 64, InRange s (64 * (8 * R)) (s + BitVec.ofNat 64 (64 * (8 * i + q)) + BitVec.ofNat 64 j) :=
    fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)
  have smp : ∀ j < 64, (s1.data.dmem.get? (s + BitVec.ofNat 64 (64 * (8 * i + q)) + BitVec.ofNat 64 j)).isSome :=
    fun j hj => hk1 _ (A.mem.kept _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact E.lines.smap _ (by omega)))
  have loff : ∀ j < 64, ¬ InRange (b - BitVec.ofNat 64 S) (S + 8)
      (lineDst base I J (8 * i + q) + BitVec.ofNat 64 j) := fun j hj h' =>
    (E.lines.apart _ hln _ (lin j hj)).2.2 (E.stk _ (call_in h'))
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data S ∧ CallRule s1.data ∧
      (∀ p, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Rd p) ∧
      ∀ p, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat p ∨ scratchRet s1.data S p → Wr p := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hsok (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩, hsok,
      .of (by rw [hsp]; exact E.al) (hm.df.trans A.df), fun p hp => ?_, fun p hp => ?_⟩
    · show Mapped s1.data.dmem (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact fun j hj => hk1 _ (A.mem.kept _ (E.lines.dmap _ hln j hj))
    · show Mapped s1.data.dmem (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      exact smp
    · show NoWrap (reg s1.data .rdi) (reg s1.data .rdx).toNat
      rw [hdi, hdx]
      exact E.lines.dnw _ hln
    · show NoWrap (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hsi, hdx]
      unfold NoWrap
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (reg s1.data .rsi) (reg s1.data .rdx).toNat
      rw [hdi, hsi, hdx]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        (E.lines.apart _ hln _ hin).1 (sin j hj)
    · show Apart (reg s1.data .rdi) (reg s1.data .rdx).toNat (rspOf s1.data) 8
      rw [hdi, hdx, hsp]
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        (E.lines.apart _ hln _ hin).2.2 (E.stk _ (stk_frame b S (by omega)))
    · rcases hp with hp | hp
      · rw [hsi, hdx] at hp
        have hlt : (p - (s + BitVec.ofNat 64 (64 * (8 * i + q)))).toNat < 64 := hp
        rw [← BarFix.at_off (s + BitVec.ofNat 64 (64 * (8 * i + q))) p]
        exact E.lines.read _ (.inl (sin _ hlt))
      · exact (E.sacc p (E.stk p (call_in (stkS p hp)))).1
    · rcases hp with hp | hp
      · rw [hdi, hdx] at hp
        exact (E.lines.acc _ hln p hp).2
      · exact (E.sacc p (E.stk p (call_in (stkS p hp)))).2
  have hcall := X64.memcpyR_claim (Rd := Rd) (Wr := Wr) hS s1.data hpre
  have es : (⟨s1.data, Kraken.label! "memcpy"⟩ : MachineState) = s1 := by
    show _ = (⟨s1.data, s1.pc⟩ : MachineState)
    rw [hpc1]
  rw [es] at hcall
  refine Eventually.bindR hcall fun s2 h => ?_
  obtain ⟨hpc2, hsp2, hU, hdf2⟩ := h
  obtain ⟨hcp, hso, hk2, hsv⟩ := ProverAsm.Witness.X64.Tramp.Copied.of_memcpy hU (by rw [hsi, hdx]; exact smp) (by
    rw [hdi, hdx]
    exact fun j hj h' => loff j hj (stkS _ (BarFix.toRet h')))
  rw [hdi, hsi, hdx] at hcp
  rw [hdi, hdx] at hso
  -- after the call
  have hs15 : reg s2.data .r15 = BitVec.ofNat 64 (8 * (8 - (q + 1))) := (hsv .r15 rfl).trans h15
  have hs12 : reg s2.data .r12 = 8#64 := (hsv .r12 rfl).trans ((keep .r12 rfl).trans A.r12)
  have hs14 : reg s2.data .r14 = 64#64 := (hsv .r14 rfl).trans ((keep .r14 rfl).trans A.r14)
  have hsbp : reg s2.data .rbp = BitVec.ofNat 64 (8 * J) := (hsv .rbp rfl).trans ((keep .rbp rfl).trans A.rbp)
  have hsd : reg s2.data c.dR = _ := (hsv c.dR sv1).trans ((keep c.dR n1).trans A.dR)
  have hss : reg s2.data c.sR = _ := (hsv c.sR sv2).trans ((keep c.sR n2).trans A.sR)
  have hcond : cLineC.eval (envZ s2.data) = true ↔ q + 1 < 8 := by
    have e : cLineC.eval (envZ s2.data) = ((low .W64 (reg s2.data .r12)).ult (low .W64 (reg s2.data .r15)) ||
      low .W64 (reg s2.data .r12) == low .W64 (reg s2.data .r15)) := rfl
    rw [e, le_test (m := 8) (n := 8 - (q + 1)) (by decide) (by decide) (by omega) hs12 hs15]
    omega
  -- memory over the line
  have hall : SameOutside st.data.dmem s2.data.dmem fun p =>
      InRange (lineDst base I J (8 * i + q)) 64 p ∨ InRange (b - BitVec.ofNat 64 S) (S + 8) p := fun p hp =>
    (hso p fun h' => hp (h'.imp_right fun h' => stkS p (BarFix.toRet h'))).trans (e1 p fun h' => hp (.inr h'))
  have fin : ∀ s3 : MachineState, Match (envZ s2.data) S2 s3.data →
      CLine c d0 f (lineDst base I J) s base b I J S i (q + 1) s3.data := fun s3 hm3 => by
    have hd3 : ∀ p, s3.data.dmem.get? p = s2.data.dmem.get? p := fun p =>
      ProverX64V3Clmul.Trace.get?_of_unwritten hm3 (wfZ _) gz fun r hr => absurd hr List.not_mem_nil
    have k3 : ∀ r, [c.dR, c.sR].contains r = false → reg s3.data r = reg s2.data r := fun r hr =>
      hm3.regs r _ (keepsRegs_get rk hr)
    refine ⟨(k3 .rsp t1).trans (hsp2.trans (by rw [hsp])), (hm3.regs _ _ (of_decide_eq_true r1)).trans ?_,
      (hm3.regs _ _ (of_decide_eq_true r2)).trans ?_, (k3 .rbp t2).trans hsbp, (k3 .r12 t3).trans hs12,
      (k3 .r14 t4).trans hs14, (k3 .r15 t5).trans hs15, hm3.df.trans hdf2, fun o h8 ho => ?_, ?_⟩
    · show BinOp.apply .add .W64 (reg s2.data .rbp) (reg s2.data c.dR) = _
      rw [ProverX64V3Clmul.Trace.add_apply, hsbp, hsd, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * (q * J) + 8 * J = 8 * ((q + 1) * J) by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]]
    · show BinOp.apply .add .W64 (reg s2.data .r14) (reg s2.data c.sR) = _
      rw [ProverX64V3Clmul.Trace.add_apply, hs14, hss, BitVec.add_comm, BitVec.add_assoc,
        show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add,
        show 64 * (8 * i + q) + 64 = 64 * (8 * i + (q + 1)) by omega]
    · refine (hd3 _).trans ((hall _ fun h' => ?_).trans (A.frame o h8 ho))
      exact h'.elim (fun h' => (E.lines.apart _ hln _ h').2.2 (E.stk _ (stk_frame b S ho))) (E.above h8 ho)
    · have hM : Drained d0 s3.data.dmem (lineDst base I J) s (8 * i + q + 1) (CopyMem b S) := by
        refine A.mem.next E hln (fun j hj => ?_) (fun p hp => ?_) fun p hp => ?_
        · rw [hd3, hcp j hj, BitVec.ofNat_add, ← BitVec.add_assoc]
          exact e1 _ fun h' => E.src _ (.inl (sin j hj)) (E.stk _ (call_in h'))
        · rw [hd3]
          exact hall p fun h' => hp (h'.imp_right .inl)
        · rw [hd3]
          exact hk2 p (hk1 p hp)
      exact hM
  refine (toRun (walk_thenAcc hk hw2 (wfZ s2.data) ⟨trivial, trivial, trivial⟩ (fun r x m hb => ?_)
    (fun r x m hb => ?_) (hpc2.trans hret) (matchZ s2.data) ⟨?_, ?_, trivial⟩))
  · simp [envZ, Env.ofMachine] at hb
  · simp [envZ, Env.ofMachine] at hb
  · rintro s3 ⟨hm3, hcs, hpc3⟩
    have h8 := hcond.mp hcs.1
    exact .done _ ⟨fin s3 hm3, fun _ => hpc3, fun h' => absurd h8 (by omega)⟩
  · rintro s3 ⟨hm3, hcs, hpc3⟩
    have hcs' : cLineC.eval (envZ s2.data) = false := hcs.1
    exact .done _ ⟨fin s3 hm3, fun h' => absurd (hcs'.symm.trans (hcond.mpr h')) Bool.false_ne_true, fun _ => hpc3⟩

/-- **The lines of a row**, from its line `q`. -/
theorem copy_lines (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : CopyCode c) (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) {i : Nat} (hi : i < R) :
    ∀ (r q : Nat) (st : MachineState), q + (r + 1) = 8 → st.pc = Host.addrOf (k + c.line) →
      CLine c d0 f (lineDst base I J) s base b I J S i q st.data →
      Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s' => s'.pc = Host.addrOf (k + c.done) ∧
        CLine c d0 f (lineDst base I J) s base b I J S i 8 s'.data) st
  | 0, q, st, hr, hpc, A => by
    refine (copy_line hS hk C E hi (by omega) hpc A).monoR fun s' ⟨A', _, h⟩ => ⟨h (by omega), ?_⟩
    rwa [show q + 1 = 8 by omega] at A'
  | r + 1, q, st, hr, hpc, A => (copy_line hS hk C E hi (by omega) hpc A).bindR fun s' ⟨A', h, _⟩ =>
      copy_lines hS hk C E hi r (q + 1) s' (by omega) (h (by omega)) A'

/-! ## A row -/

omit [Host] in
/-- Where a copy's slots are in the frame. -/
theorem copy_off (hc : c = copyA ∨ c = copyB) :
    (∀ o ∈ [c.oL, c.oD, c.oS], o ∈ [24, 40, 48, 96, 120, 128, 136] ∧ 8 ≤ o ∧ o + 8 ≤ 520) ∧
      ∀ o ∈ [32, 120, 128, c.oW, c.oI], 8 ≤ o ∧ o + 8 ≤ 520 ∧ (o + 8 ≤ c.oL ∨ c.oL + 8 ≤ o) ∧
        (o + 8 ≤ c.oD ∨ c.oD + 8 ≤ o) ∧ (o + 8 ≤ c.oS ∨ c.oS + 8 ≤ o) := by
  rcases hc with rfl | rfl <;> decide

/-- The frame is data memory wherever a copy is. -/
theorem CopyEnv.mapF (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {d : DataMem} (hk : Kept d0 d) : Mapped d b 520 :=
  fun j hj => hk _ (by
    rw [frame_shift b S j]
    exact E.smap _ (by omega))

/-- The accesses to the frame. -/
theorem CopyEnv.accF (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {j : Nat} (hj : j < 520) :
    Rd (b + BitVec.ofNat 64 j) ∧ Wr (b + BitVec.ofNat 64 j) := E.sacc _ (E.stk _ (stk_frame b S hj))

/-- A walk that writes only the slots `os` of the frame writes only what a copy may. -/
theorem CopyEnv.slots (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) {env : Env} {S' : SState} {m : MachineData}
    (hm : Match env S' m) (hwf : env.WFRo) (hb0 : env.regions[0]? = some (b, 520))
    (gw : ProverX64V3Clmul.Trace.writesIn [0] S' = true) {ws : List (Nat × Nat)}
    (gm : ProverX64V3Clmul.Runtime.keepsOff 0 520 ws S'.mem = true)
    (ho : ∀ ab ∈ ws, ab.1 ∈ [24, 40, 48, 96, 120, 128, 136] ∧ ab.1 + 8 ≤ 520 ∧ ab.2 = ab.1 + 8) :
    SameOutside env.mem0 m.dmem (CopyMem b S) := fun p hp => by
  by_cases hin : InRange b 520 p
  · rw [← BarFix.at_off b p] at hp ⊢
    have hlt : (p - b).toNat < 520 := hin
    refine keep_byte hm hb0 gm hin fun ab hab h' => ?_
    obtain ⟨h1, h2, h3⟩ := ho ab hab
    rw [h3] at h'
    exact hp (.inr ⟨ab.1, h1, (frame_iff E.high hlt h2 (by decide)).mpr h'⟩)
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr x n hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

/-- **What the frame `f` has over the lines of row `i`**: the row's three saved words, and the words of the copy. -/
@[expose] def RowSaved (c : Copy) (s pass base b : BitVec 64) (R I i : Nat) (f : DataMem) : Prop :=
  WordAt f (b + BitVec.ofNat 64 c.oL) 8 (BitVec.ofNat 64 (64 * (R - i))).toNat ∧
    WordAt f (b + BitVec.ofNat 64 c.oD) 8 (base + BitVec.ofNat 64 (8 * (i * I))).toNat ∧
    WordAt f (b + BitVec.ofNat 64 c.oS) 8 (s + BitVec.ofNat 64 (64 * (8 * i))).toNat ∧
    ∀ w ∈ copyWords c pass I, WordAt f (b + BitVec.ofNat 64 w.1) 8 w.2.toNat

omit [Host] in
/-- The environment of a row's head is well formed. -/
theorem envHC_wf {d : MachineData} (hm : Mapped d.dmem b 520) (hb : b.toNat + 520 ≤ 2 ^ 64) : (envHC b d).WFRo := by
  refine Env.wf_of_ro ⟨⟨hm, hb⟩, trivial⟩ fun r r' x x' m m' _ hne e1 e2 => ?_
  have h3 : r < 1 := (List.getElem?_eq_some_iff.mp e1).1
  have h3' : r' < 1 := (List.getElem?_eq_some_iff.mp e2).1
  exact absurd (by omega) hne

omit [Host] in
/-- The environment of a row's end is well formed. -/
theorem envR_wf {d : MachineData} (hm : Mapped d.dmem b 520) (hb : b.toNat + 520 ≤ 2 ^ 64) : (envR b d).WFRo := by
  refine Env.wf_of_ro ⟨⟨hm, hb⟩, trivial⟩ fun r r' x x' m m' hr hne e1 _ => ?_
  have h3 : r < 1 := (List.getElem?_eq_some_iff.mp e1).1
  obtain rfl : r = 0 := by omega
  exact absurd List.mem_cons_self hr

/-- A word that a row's head reads. -/
theorem envHC_load {d : MachineData} {o v : Nat} (h : WordAt d.dmem (b + BitVec.ofNat 64 o) 8 v) :
    (envHC b d).load 0 o 8 = BitVec.ofNat 64 v := ProverX64V3Clmul.Trace.eval_load h

/-- A word that a row's end reads. -/
theorem envR_load {d : MachineData} {o v : Nat} (h : WordAt d.dmem (b + BitVec.ofNat 64 o) 8 v) :
    (envR b d).load 0 o 8 = BitVec.ofNat 64 v := ProverX64V3Clmul.Trace.eval_load h

/-- The registers and the df after a row's head, from the data `d`. -/
theorem head_regs (hc : c = copyA ∨ c = copyB) {d m : MachineData} {S1 : SState} (hm : Match (envHC b d) S1 m)
    (ok : headOkC c S1 = true) (hW : WordAt d.dmem (b + BitVec.ofNat 64 c.oW) 8 64) :
    reg m .rsp = b + 8#64 ∧ reg m .r15 = BitVec.ofNat 64 64 ∧ reg m c.dR = reg d c.dR ∧ reg m c.sR = reg d c.sR ∧
      reg m .rbp = reg d .rbp ∧ reg m .r12 = reg d .r12 ∧ reg m .r14 = reg d .r14 ∧ m.df = d.df := by
  obtain ⟨-, -, ⟨u1, u2, -⟩, -, -⟩ := copy_regs hc
  simp only [headOkC, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, -⟩, -⟩, -⟩, gk⟩, -⟩, -⟩ := ok
  have keep : ∀ r, [Reg64.rsp, .r15].contains r = false → reg m r = reg d r := fun r hr =>
    hm.regs r _ (keepsRegs_get gk hr)
  exact ⟨hm.regs .rsp _ (of_decide_eq_true g1), (hm.regs .r15 _ (of_decide_eq_true g2)).trans (envHC_load hW),
    keep _ u1, keep _ u2, keep .rbp rfl, keep .r12 rfl, keep .r14 rfl, hm.df⟩

/-- The row saved in the frame by a row's head. -/
theorem head_saved (hc : c = copyA ∨ c = copyB) {d m : MachineData} {S1 : SState} (hm : Match (envHC b d) S1 m)
    (ok : headOkC c S1 = true) : WordAt m.dmem (b + BitVec.ofNat 64 c.oL) 8 (reg d c.lR).toNat ∧
      WordAt m.dmem (b + BitVec.ofNat 64 c.oD) 8 (reg d c.dR).toNat ∧
      WordAt m.dmem (b + BitVec.ofNat 64 c.oS) 8 (reg d c.sR).toNat := by
  obtain ⟨hslot, -⟩ := copy_off hc
  have pL := (hslot c.oL (by simp)).2.2
  have pD := (hslot c.oD (by simp)).2.2
  have pS := (hslot c.oS (by simp)).2.2
  simp only [headOkC, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨-, g3⟩, g4⟩, g5⟩, -⟩, -⟩, -⟩ := ok
  have hb0 : (envHC b d).regions[0]? = some (b, 520) := rfl
  exact ⟨wrote_word hm hb0 pL g3 rfl, wrote_word hm hb0 pD g4 rfl, wrote_word hm hb0 pS g5 rfl⟩

/-- The bytes that a row's head writes. -/
theorem head_mem (hc : c = copyA ∨ c = copyB) {d m : MachineData} {S1 : SState}
    (E : CopyEnv d0 dst s pass b R J S Stk Rd Wr) (hm : Match (envHC b d) S1 m) (hwf : (envHC b d).WFRo)
    (ok : headOkC c S1 = true) : SameOutside d.dmem m.dmem (CopyMem b S) ∧
      ∀ w ∈ [32, 120, 128, c.oW, c.oI], ∀ j < 8,
        m.dmem.get? (b + BitVec.ofNat 64 (w + j)) = d.dmem.get? (b + BitVec.ofNat 64 (w + j)) := by
  obtain ⟨hslot, hfree⟩ := copy_off hc
  have pL := hslot c.oL (by simp)
  have pD := hslot c.oD (by simp)
  have pS := hslot c.oS (by simp)
  simp only [headOkC, Bool.and_eq_true] at ok
  obtain ⟨⟨-, gw⟩, gm⟩ := ok
  have hb0 : (envHC b d).regions[0]? = some (b, 520) := rfl
  refine ⟨E.slots hm hwf hb0 gw gm fun ab hab => ?_, fun w hw j hj => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl
    · exact ⟨pL.1, pL.2.2, rfl⟩
    · exact ⟨pD.1, pD.2.2, rfl⟩
    · exact ⟨pS.1, pS.2.2, rfl⟩
  · obtain ⟨-, f2, f3, f4, f5⟩ := hfree w hw
    refine keep_byte hm hb0 gm (by omega) fun ab hab => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;> simp only <;> omega

/-- **The state at a row's first line**, from the data after its head. -/
theorem head_line (hc : c = copyA ∨ c = copyB) (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) {i : Nat}
    (hi : i < R) {d m : MachineData} (A : CRow c d0 (lineDst base I J) s pass base b R I J S i d) {S1 : SState}
    (hm : Match (envHC b d) S1 m) (hwf : (envHC b d).WFRo) (ok : headOkC c S1 = true) :
    CLine c d0 m.dmem (lineDst base I J) s base b I J S i 0 m := by
  have hW : WordAt d.dmem (b + BitVec.ofNat 64 c.oW) 8 64 := A.words (c.oW, 64#64) (by simp [copyWords])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := head_regs hc hm ok hW
  have hM : Drained d0 m.dmem (lineDst base I J) s (8 * i) (CopyMem b S) :=
    A.mem.slots E (by omega) (head_mem hc E hm hwf ok).1 (hm.kept_ro hwf)
  have hd : reg m c.dR = base + BitVec.ofNat 64 (8 * (i * I)) + BitVec.ofNat 64 (8 * (0 * J)) := by
    rw [g3, A.dR, Nat.zero_mul, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  exact ⟨g1, hd, g4.trans A.sR, g5.trans A.rbp, g6.trans A.r12, g7.trans A.r14, g2, g8.trans A.df, fun _ _ _ => rfl, hM⟩

/-- **The frame over the row**, from the data after its head. -/
theorem head_frame (hc : c = copyA ∨ c = copyB) (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr)
    {i : Nat} {d m : MachineData} (A : CRow c d0 (lineDst base I J) s pass base b R I J S i d) {S1 : SState}
    (hm : Match (envHC b d) S1 m) (hwf : (envHC b d).WFRo) (ok : headOkC c S1 = true) :
    RowSaved c s pass base b R I i m.dmem := by
  obtain ⟨w1, w2, w3⟩ := head_saved hc hm ok
  rw [A.lR] at w1
  rw [A.dR] at w2
  rw [A.sR] at w3
  refine ⟨w1, w2, w3, fun w hw => (A.words w hw).of_agree fun j hj => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (head_mem hc E hm hwf ok).2 w.1 (List.mem_map_of_mem (f := Prod.fst) hw) j hj

/-- **The head of a row**: the row saved in the frame, then its first line. -/
theorem copy_head (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : CopyCode c)
    (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) {i : Nat} (hi : i < R)
    (hpc : st.pc = Host.addrOf (k + c.head)) (A : CRow c d0 (lineDst base I J) s pass base b R I J S i st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s1 => s1.pc = Host.addrOf (k + c.line) ∧
      CLine c d0 s1.data.dmem (lineDst base I J) s base b I J S i 0 s1.data ∧
      RowSaved c s pass base b R I i s1.data.dmem) st := by
  obtain ⟨S1, hw, ok⟩ := C.head
  have hwf := envHC_wf (d := st.data) (E.mapF A.mem.kept) E.high
  have hm0 : Match (envHC b st.data) sHeadC st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = b + BitVec.ofInt 64 8
    rw [A.rsp]
    rfl
  have hE : ∀ (r : Nat) (x : BitVec 64) (m : Nat), (envHC b st.data).regions[r]? = some (x, m) → ∀ j < m,
      Rd (x + BitVec.ofNat 64 j) ∧ Wr (x + BitVec.ofNat 64 j) := fun r x m hb j hj => by
    rcases r with _ | r
    · cases hb
      exact E.accF hj
    · simp [envHC, Env.ofMachine] at hb
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial⟩ (fun r x m hb j hj => (hE r x m hb j hj).1)
    (fun r x m hb _ j hj => (hE r x m hb j hj).2) hpc hm0 ⟨fun s1 hs => ?_, trivial⟩
  exact .done _ ⟨hs.2.2, head_line C.either E hi A hs.1 hwf ok, head_frame C.either E A hs.1 hwf ok⟩

/-- A word of the row's frame, at the row's end. -/
theorem saved_load {i o : Nat} {v : BitVec 64} {d : MachineData}
    (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d) (h8 : 8 ≤ o) (h520 : o + 8 ≤ 520)
    (hv : WordAt f (b + BitVec.ofNat 64 o) 8 v.toNat) : (envR b d).load 0 o 8 = v := by
  have h : WordAt d.dmem (b + BitVec.ofNat 64 o) 8 v.toNat := hv.of_agree fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact L.frame (o + j) (by omega) (by omega)
  rw [envR_load h]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

/-- The words left after the row. -/
theorem tail_left {i : Nat} (hc : c = copyA ∨ c = copyB) (hi : i < R) (F : RowSaved c s pass base b R I i f)
    {d : MachineData} (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d) :
    (envR b d).load 0 128 8 = BitVec.ofNat 64 64 ∧
      (leftC c).eval (envR b d) = BitVec.ofNat 64 (64 * (R - (i + 1))) := by
  have pL := ((copy_off hc).1 c.oL (by simp)).2
  have v128 : (envR b d).load 0 128 8 = BitVec.ofNat 64 64 :=
    saved_load (v := 64#64) L (by decide) (by decide) (F.2.2.2 (128, 64#64) (by simp [copyWords]))
  refine ⟨v128, ?_⟩
  show BinOp.apply .sub .W64 ((envR b d).load 0 c.oL 8) ((envR b d).load 0 128 8) = _
  rw [saved_load L pL.1 pL.2 F.1, v128]
  exact sub_step hi

/-- **The test of the last row.** -/
theorem tail_test {i : Nat} (hc : c = copyA ∨ c = copyB) (hi : i < R) (hR : 64 * R < 2 ^ 64)
    (F : RowSaved c s pass base b R I i f) {d : MachineData}
    (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d) : (cRowC c).eval (envR b d) = true ↔ i + 1 < R := by
  obtain ⟨v128, hleft⟩ := tail_left hc hi F L
  have hn : 64 * (R - (i + 1)) < 2 ^ 64 := by omega
  have e : (cRowC c).eval (envR b d) = ((low .W64 ((envR b d).load 0 128 8)).ult
      (low .W64 ((leftC c).eval (envR b d))) ||
        low .W64 ((envR b d).load 0 128 8) == low .W64 ((leftC c).eval (envR b d))) := rfl
  rw [e]
  refine (le_test (m := 64) (n := R - (i + 1)) (by decide) (by decide) hn v128 hleft).trans ?_
  omega

omit [Host] in
/-- A row's address in the window, one row on. -/
theorem dst_step (x : BitVec 64) (i I : Nat) : BitVec.ofNat 64 (8 * I) + (x + BitVec.ofNat 64 (8 * (i * I))) =
    x + BitVec.ofNat 64 (8 * ((i + 1) * I)) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine congrArg (fun n => x + BitVec.ofNat 64 n) ?_
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]

omit [Host] in
/-- A row's address in the group, one row on. -/
theorem src_step (x : BitVec 64) (i : Nat) : BitVec.ofNat 64 512 + (x + BitVec.ofNat 64 (64 * (8 * i))) =
    x + BitVec.ofNat 64 (64 * (8 * (i + 1))) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine congrArg (fun n => x + BitVec.ofNat 64 n) ?_
  omega

/-- A sum of two words of the frame, at a row's end: all values are variables. -/
theorem envR_sum {d : MachineData} {o o' : Nat} (v v' : BitVec 64)
    (hf : ∀ p, 8 ≤ p → p < 520 → d.dmem.get? (b + BitVec.ofNat 64 p) = f.get? (b + BitVec.ofNat 64 p))
    (ho : 8 ≤ o ∧ o + 8 ≤ 520) (ho' : 8 ≤ o' ∧ o' + 8 ≤ 520) (h : WordAt f (b + BitVec.ofNat 64 o) 8 v.toNat)
    (h' : WordAt f (b + BitVec.ofNat 64 o') 8 v'.toNat) :
    (Sym.bin .add .W64 (.load 0 o 8) (.load 0 o' 8)).eval (envR b d) = v + v' := by
  have w : ∀ (p : Nat) (x : BitVec 64), 8 ≤ p ∧ p + 8 ≤ 520 → WordAt f (b + BitVec.ofNat 64 p) 8 x.toNat →
      (envR b d).load 0 p 8 = x := fun p x hp hx => by
    have hd : WordAt d.dmem (b + BitVec.ofNat 64 p) 8 x.toNat := hx.of_agree fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hf (p + j) (by omega) (by omega)
    rw [envR_load hd]
    exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  show BinOp.apply .add .W64 ((envR b d).load 0 o 8) ((envR b d).load 0 o' 8) = v + v'
  rw [ProverX64V3Clmul.Trace.add_apply, w o v ho h, w o' v' ho' h']

omit [Host] in
/-- The three saved words of a row, and a word of the copy. -/
theorem RowSaved.atDst {i : Nat} (F : RowSaved c s pass base b R I i f) :
    WordAt f (b + BitVec.ofNat 64 c.oD) 8 (base + BitVec.ofNat 64 (8 * (i * I))).toNat := F.2.1

omit [Host] in
theorem RowSaved.atSrc {i : Nat} (F : RowSaved c s pass base b R I i f) :
    WordAt f (b + BitVec.ofNat 64 c.oS) 8 (s + BitVec.ofNat 64 (64 * (8 * i))).toNat := F.2.2.1

omit [Host] in
theorem RowSaved.word {i o : Nat} {v : BitVec 64} (F : RowSaved c s pass base b R I i f)
    (h : (o, v) ∈ copyWords c pass I) : WordAt f (b + BitVec.ofNat 64 o) 8 v.toNat := F.2.2.2 (o, v) h

omit [Host] in
/-- The copy's stride and its row's 512 bytes are among its words. -/
theorem copyWords_mem (c : Copy) (pass : BitVec 64) (I : Nat) :
    (c.oI, BitVec.ofNat 64 (8 * I)) ∈ copyWords c pass I ∧ (120, BitVec.ofNat 64 512) ∈ copyWords c pass I := by
  unfold copyWords
  generalize BitVec.ofNat 64 (8 * I) = x
  exact ⟨.tail _ (.tail _ (.tail _ (.tail _ (.head _)))), .tail _ (.head _)⟩

omit [Host] in
/-- Where the slots of the two sums are. -/
theorem copy_sums (hc : c = copyA ∨ c = copyB) : (8 ≤ c.oI ∧ c.oI + 8 ≤ 520) ∧ (8 ≤ c.oD ∧ c.oD + 8 ≤ 520) ∧
    (8 ≤ 120 ∧ 120 + 8 ≤ 520) ∧ 8 ≤ c.oS ∧ c.oS + 8 ≤ 520 := by
  rcases hc with rfl | rfl <;> decide

/-- The next row's address in the window. -/
theorem tail_dst {i : Nat} (hc : c = copyA ∨ c = copyB) (F : RowSaved c s pass base b R I i f) {d : MachineData}
    (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d) :
    (Sym.bin .add .W64 (.load 0 c.oI 8) (.load 0 c.oD 8)).eval (envR b d) =
      base + BitVec.ofNat 64 (8 * ((i + 1) * I)) :=
  (envR_sum (BitVec.ofNat 64 (8 * I)) (base + BitVec.ofNat 64 (8 * (i * I))) L.frame (copy_sums hc).1
    (copy_sums hc).2.1 (F.word (copyWords_mem c pass I).1) F.atDst).trans (dst_step base i I)

/-- The next row's address in the group. -/
theorem tail_src {i : Nat} (hc : c = copyA ∨ c = copyB) (F : RowSaved c s pass base b R I i f) {d : MachineData}
    (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d) :
    (Sym.bin .add .W64 (.load 0 120 8) (.load 0 c.oS 8)).eval (envR b d) =
      s + BitVec.ofNat 64 (64 * (8 * (i + 1))) :=
  (envR_sum (BitVec.ofNat 64 512) (s + BitVec.ofNat 64 (64 * (8 * i))) L.frame (copy_sums hc).2.2.1
    (copy_sums hc).2.2.2 (F.word (copyWords_mem c pass I).2) F.atSrc).trans (src_step s i)

/-- Memory at the end of a row: as before it, so all its lines are copied. -/
theorem tail_mem {i : Nat} {d m : MachineData} (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d)
    {S2 : SState} (hm : Match (envR b d) S2 m) (hwf : (envR b d).WFRo) (ok : rowOkC c S2 = true) :
    (∀ p, m.dmem.get? p = d.dmem.get? p) ∧ Drained d0 m.dmem (lineDst base I J) s (8 * (i + 1)) (CopyMem b S) := by
  simp only [rowOkC, Bool.and_eq_true] at ok
  have hd : ∀ p, m.dmem.get? p = d.dmem.get? p := fun p =>
    ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf ok.2 fun r hr => absurd hr List.not_mem_nil
  have hm8 : Drained d0 d.dmem (lineDst base I J) s (8 * (i + 1)) (CopyMem b S) := L.mem
  refine ⟨hd, fun c' hc' j hj => (hd _).trans (hm8.done c' hc' j hj), fun p hp => (hd p).trans (hm8.same p hp),
    fun p hp => ?_⟩
  rw [hd]
  exact hm8.kept p hp

/-- The registers at the end of a row. -/
theorem tail_regs (hc : c = copyA ∨ c = copyB) {d m : MachineData} {S2 : SState} (hm : Match (envR b d) S2 m)
    (ok : rowOkC c S2 = true) : reg m .rsp = b + 8#64 ∧ reg m .r15 = (envR b d).load 0 32 8 ∧
      reg m c.lR = (leftC c).eval (envR b d) ∧
      reg m c.dR = (Sym.bin .add .W64 (.load 0 c.oI 8) (.load 0 c.oD 8)).eval (envR b d) ∧
      reg m c.sR = (Sym.bin .add .W64 (.load 0 120 8) (.load 0 c.oS 8)).eval (envR b d) ∧
      reg m .rbp = reg d .rbp ∧ reg m .r12 = reg d .r12 ∧ reg m .r14 = reg d .r14 ∧ m.df = d.df := by
  obtain ⟨-, -, -, -, ⟨v1, v2, v3⟩⟩ := copy_regs hc
  simp only [rowOkC, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, rk⟩, -⟩ := ok
  exact ⟨hm.regs .rsp _ (of_decide_eq_true r1), hm.regs .r15 _ (of_decide_eq_true r2),
    hm.regs _ _ (of_decide_eq_true r3), hm.regs _ _ (of_decide_eq_true r4), hm.regs _ _ (of_decide_eq_true r5),
    hm.regs .rbp _ (keepsRegs_get rk v1), hm.regs .r12 _ (keepsRegs_get rk v2), hm.regs .r14 _ (keepsRegs_get rk v3),
    hm.df⟩

/-- **The state at the next row.** -/
theorem tail_next {i : Nat} (hc : c = copyA ∨ c = copyB) (hi : i < R) (F : RowSaved c s pass base b R I i f)
    {d m : MachineData} (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 d) {S2 : SState}
    (hm : Match (envR b d) S2 m) (hwf : (envR b d).WFRo) (ok : rowOkC c S2 = true) :
    CRow c d0 (lineDst base I J) s pass base b R I J S (i + 1) m := by
  obtain ⟨g1, -, g3, g4, g5, g6, g7, g8, g9⟩ := tail_regs hc hm ok
  obtain ⟨hd, hM⟩ := tail_mem L hm hwf ok
  refine ⟨g1, g4.trans (tail_dst hc F L), g5.trans (tail_src hc F L), g3.trans (tail_left hc hi F L).2,
    g6.trans L.rbp, g7.trans L.r12, g8.trans L.r14, g9.trans L.df, fun w hw => ?_, hM⟩
  have ho : w.1 ∈ [32, 120, 128, c.oW, c.oI] := List.mem_map_of_mem (f := Prod.fst) hw
  obtain ⟨f1, f2, -⟩ := (copy_off hc).2 _ ho
  refine (F.2.2.2 w hw).of_agree fun j hj => ?_
  rw [hd, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact L.frame _ (by omega) (by omega)

/-- **The end of a row**: then the next row, or the end of the block. -/
theorem copy_tail (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (C : CopyCode c)
    (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) {i : Nat} (hi : i < R) (hR : 64 * R < 2 ^ 64)
    (hpc : st.pc = Host.addrOf (k + c.done)) (F : RowSaved c s pass base b R I i f)
    (L : CLine c d0 f (lineDst base I J) s base b I J S i 8 st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => (i + 1 < R → s'.pc = Host.addrOf (k + c.head) ∧
        CRow c d0 (lineDst base I J) s pass base b R I J S (i + 1) s'.data) ∧
      (i + 1 = R → BlockOut k d0 (lineDst base I J) s pass (b + 8#64) R (CopyMem b S) s')) st := by
  obtain ⟨S2, hw2, ok⟩ := C.row
  have hcond := tail_test C.either hi hR F L
  have hwf := envR_wf (d := st.data) (E.mapF L.mem.kept) E.high
  have hm0 : Match (envR b st.data) sRowB st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = b + BitVec.ofInt 64 8
    rw [L.rsp]
    rfl
  have hE : ∀ (r : Nat) (x : BitVec 64) (m : Nat), (envR b st.data).regions[r]? = some (x, m) → ∀ j < m,
      Rd (x + BitVec.ofNat 64 j) ∧ Wr (x + BitVec.ofNat 64 j) := fun r x m hb j hj => by
    rcases r with _ | r
    · cases hb
      exact E.accF hj
    · simp [envR, Env.ofMachine] at hb
  refine walk_thenAcc hk hw2 hwf ⟨trivial, trivial, trivial⟩ (fun r x m hb j hj => (hE r x m hb j hj).1)
    (fun r x m hb _ j hj => (hE r x m hb j hj).2) hpc hm0 ⟨fun s3 hs => ?_, fun s3 hs => ?_, trivial⟩
  · have hlt := hcond.mp hs.2.1.1
    exact .done _ ⟨fun _ => ⟨hs.2.2, tail_next C.either hi F L hs.1 hwf ok⟩, fun h' => absurd hlt (by omega)⟩
  · have hcs : (cRowC c).eval (envR b st.data) = false := hs.2.1.1
    refine .done _ ⟨fun h' => absurd (hcs.symm.trans (hcond.mpr h')) Bool.false_ne_true, fun he => ?_⟩
    obtain ⟨g1, g2, -, -, -, -, -, -, g9⟩ := tail_regs C.either hs.1 ok
    have hM := (tail_mem L hs.1 hwf ok).2
    rw [he] at hM
    have v32 := saved_load (v := pass) L (o := 32) (by decide) (by decide)
      (F.2.2.2 (32, pass) (by simp [copyWords]))
    exact ⟨hs.2.2, g1, g2.trans v32, g9.trans L.df, hM⟩

/-- **One row**: then the next row, or the end of the block. -/
theorem copy_row (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : CopyCode c) (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) {i : Nat} (hi : i < R)
    (hR : 64 * R < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + c.head))
    (A : CRow c d0 (lineDst base I J) s pass base b R I J S i st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s' => (i + 1 < R → s'.pc = Host.addrOf (k + c.head) ∧
        CRow c d0 (lineDst base I J) s pass base b R I J S (i + 1) s'.data) ∧
      (i + 1 = R → BlockOut k d0 (lineDst base I J) s pass (b + 8#64) R (CopyMem b S) s')) st :=
  (toRun (copy_head hk C E hi hpc A)).bindR fun s1 ⟨hpc1, L, F⟩ =>
    (copy_lines hS hk C E hi 7 0 s1 rfl hpc1 L).bindR fun _ ⟨hpc2, L2⟩ => toRun (copy_tail hk C E hi hR hpc2 F L2)

/-- **A copy with `memcpy`**, from its row `i` to the end of the block. -/
theorem copy_rows (hS : rt.budget ≤ S) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (C : CopyCode c) (E : CopyEnv d0 (lineDst base I J) s pass b R J S Stk Rd Wr) (hR : 64 * R < 2 ^ 64) :
    ∀ (r i : Nat) (st : MachineState), i + (r + 1) = R → st.pc = Host.addrOf (k + c.head) →
      CRow c d0 (lineDst base I J) s pass base b R I J S i st.data →
      Eventually (RunStepIn Host.exe rt.loose Rd Wr)
        (BlockOut k d0 (lineDst base I J) s pass (b + 8#64) R (CopyMem b S)) st
  | 0, i, st, hr, hpc, A => (copy_row hS hk C E (by omega) hR hpc A).monoR fun _ h => h.2 (by omega)
  | r + 1, i, st, hr, hpc, A => (copy_row hS hk C E (by omega) hR hpc A).bindR fun s' h => by
      obtain ⟨hpc', A'⟩ := h.1 (by omega)
      exact copy_rows hS hk C E hR r (i + 1) s' (by omega) hpc' A'

end

end

#guard_axioms copy_rows

end ProverX64V3Clmul.Ntt.GatheredRun
