module

public import ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
import all ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks

/-!
# The segments of futex `Once::call` on its frame and the `Once` word (threads, a thread's start)

The walks of `Start/OnceWalks.lean` as runs whose steps read and write only `Once::call`'s frame (the 112 bytes at
`fb`: the 104 below the return address and the return address) and the record's `Once` word (the 4 bytes at `w`),
`OAcc fb w`. After the prologue a thread stands at a place `j` (`OAt`): RSP `fb`, RBP `fb + 96`, RBX `w`. On the start's
path the word is futex INCOMPLETE `3` (`StartRecord.once`) and no other thread queues on it (only the worker
initialises its own record):

- `oHead_run` (0 → the GOT loads at 14): the callee-saved registers pushed (`OSaved`), the closure's data and vtable
  stored at `fb + 24` and `fb + 16`, R12 the word, R13 `fb + 40`;
- `oLoop_run` (20, R12 and the word `3`): the `lock cmpxchgl` makes the word RUNNING `1`, and the closure is called
  (76) with RSI the `OnceState` at `fb + 32` (its word `0`, its `poisoned` byte `0`), RDI and RAX the stored data and
  vtable;
- `oAfter_run` (77, the `OnceState` word `0`, the `Once` word `1`): the `xchgl` of COMPLETE `0`; no waiter queued
  (bit `4` clear), so no futex wake: to the return (95, `ORet`) with the registers restored from the frame.
-/

namespace ProverAsm.Threads.Start.Once

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- `Once::call`'s walks' environment: region 0 its frame, the 112 bytes at `fb`; region 1 the `Once` word at `w`. -/
abbrev envO (fb w : BitVec 64) (u : MachineData) : Env := Env.ofMachine u [(fb, 112), (w, 4)] (fun _ ↦ 0) 0

/-- The bytes `Once::call`'s walks touch: its frame and the `Once` word. -/
def OIn (fb w q : BitVec 64) : Prop := InRange fb 112 q ∨ InRange w 4 q

/-- A step that reads and writes only `Once::call`'s frame and the `Once` word, from a directive of the start's
functions (`CodePc`). -/
abbrev OAcc [Host] (fb w : BitVec 64) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1Acc (OIn fb w) (OIn fb w) Host.exe s P ∧ CodePc s.pc

/-- **A thread at `Once::call`'s entry** (placed at `k`): RSP the return address's slot, `fb + 104`; RDI the `Once`
word `w`; the frame and the word mapped. -/
structure OEntry [Host] (k : Nat) (fb w : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 0)
  rsp : rspOf st.data = fb + 104#64
  rdi : reg st.data .rdi = w
  mapped : Mapped st.data.dmem fb 112
  once : Mapped st.data.dmem w 4

/-- **A thread in `Once::call` at its place `j`**, after the prologue: RSP `fb`, RBP `fb + 96`, RBX the `Once` word
`w`; the frame and the word mapped. -/
structure OAt [Host] (k : Nat) (fb w : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fb
  rbp : reg st.data .rbp = fb + 96#64
  rbx : reg st.data .rbx = w
  mapped : Mapped st.data.dmem fb 112
  once : Mapped st.data.dmem w 4

/-- The frame's word at `fb + o` in `d`, as a register holds it. -/
def frW (d : DataMem) (fb : BitVec 64) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf d (fb + BitVec.ofNat 64 o) 8)

/-- **The prologue's saved words**: RBX, R12 to R15 and RBP of `u` at `fb + 56` to `fb + 96`, in `d`. -/
structure OSaved (d : DataMem) (fb : BitVec 64) (u : MachineData) : Prop where
  rbx : frW d fb 56 = reg u .rbx
  r12 : frW d fb 64 = reg u .r12
  r13 : frW d fb 72 = reg u .r13
  r14 : frW d fb 80 = reg u .r14
  r15 : frW d fb 88 = reg u .r15
  rbp : frW d fb 96 = reg u .rbp

/-- **At the return** (95): RSP the return address's slot, the callee-saved registers and RBP the frame's words at the
segment's start (in `u`'s memory), the frame and the word mapped. -/
structure ORet [Host] (k : Nat) (fb w : BitVec 64) (u : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 95)
  rsp : rspOf st.data = fb + 104#64
  rbx : reg st.data .rbx = frW u.dmem fb 56
  r12 : reg st.data .r12 = frW u.dmem fb 64
  r13 : reg st.data .r13 = frW u.dmem fb 72
  r14 : reg st.data .r14 = frW u.dmem fb 80
  r15 : reg st.data .r15 = frW u.dmem fb 88
  rbp : reg st.data .rbp = frW u.dmem fb 96
  mapped : Mapped st.data.dmem fb 112
  once : Mapped st.data.dmem w 4

/-- The closure's regions (`cEntry`'s): its frame (16 bytes at `cb`, the return address at `cb + 8`), its data (the
slot at `a`), the environment (16 bytes at `e`), the value's slot (at `vs`) and the record's handle word (at `h`). -/
abbrev cRegions (cb a e vs h : BitVec 64) : List (BitVec 64 × Nat) := [(cb, 16), (a, 8), (e, 16), (vs, 8), (h, 8)]

/-- The closure walk's environment. -/
abbrev envC (cb a e vs h : BitVec 64) (u : MachineData) : Env :=
  Env.ofMachine u (cRegions cb a e vs h) (fun _ ↦ 0) 0

/-- The bytes the closure touches: its regions. -/
def CIn (cb a e vs h q : BitVec 64) : Prop := ∃ x ∈ cRegions cb a e vs h, InRange x.1 x.2 q

/-- A step that reads and writes only the closure's regions, from a directive of the start's functions
(`CodePc`). -/
abbrev CAcc [Host] (cb a e vs h : BitVec 64) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1Acc (CIn cb a e vs h) (CIn cb a e vs h) Host.exe s P ∧ CodePc s.pc

end

public section

section
variable [Host] {k : Nat} {fb w : BitVec 64}

omit [Host] in
theorem envO_wf {u : MachineData} (hf : Mapped u.dmem fb 112) (hfn : NoWrap fb 112) (hw : Mapped u.dmem w 4)
    (hwn : NoWrap w 4) (hap : Apart fb 112 w 4) : (envO fb w u).WF :=
  Env.wf_of ⟨⟨hf, hfn⟩, ⟨hw, hwn⟩, trivial⟩ (List.pairwise_pair.mpr hap)

omit [Host] in
theorem envO_in {u : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envO fb w u).regions[r]? = some (b, n) → ∀ i < n,
      OIn fb w (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  match r, hb with
  | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
  | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
  | _ + 2, hb => simp at hb

/-- **A walk on the frame and the `Once` word**, of `Once::call` placed at `k`, from its place `i` and a start state
`S0` that the thread matches; each step from a directive of `Once::call` (`CodePc`). -/
theorem owalk {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S0 : SState} {lv : List Leaf}
    (hp : Placed ProverX64V3Clmul.Isa.OnceCall.code k)
    (hwk : run ProverX64V3Clmul.Isa.OnceCall.code jt cuts i S0 = some lv) (hfn : NoWrap fb 112) (hwn : NoWrap w 4)
    (hap : Apart fb 112 w 4) {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped u.data.dmem fb 112)
    (hw : Mapped u.data.dmem w 4) (hm : Match (envO fb w u.data) S0 u.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (envO fb w u.data) k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envO fb w u.data) k st → Eventually (OAcc fb w) Q st) lv) :
    Eventually (OAcc fb w) Q u :=
  walkOk (C := fun _ ↦ True) hp hwk (envO_wf hf hfn hw hwn hap).toWFRo envO_in (fun r b n h _ ↦ envO_in r b n h) hpc
    hm hret cont (fun _ _ ↦ trivial) (fun _ _ hj ↦ codePc_of hp (by simp [startCodes]) hj) trivial

theorem oFr_match {u : MachineData} (h : rspOf u = fb) (hb : reg u .rbp = fb + 96#64) (hx : reg u .rbx = w) :
    Match (envO fb w u) oFr u :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], by
    show reg u .rbp = fb + BitVec.ofInt 64 96
    rw [hb]; rfl, by
    show reg u .rbx = w + BitVec.ofInt 64 0
    rw [hx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial

theorem reg_evalO {u : MachineData} (r : Reg64) : (Sym.reg r).eval (envO fb w u) = reg u r := rfl

theorem once_evalO {u : MachineData} (hw : Mapped u.dmem w 4) :
    (Sym.load 1 0 4).eval (envO fb w u) = BitVec.ofNat 64 (wordOf u.dmem w 4) :=
  Hrk.load_eval (by show w + BitVec.ofNat 64 0 = w; rw [BitVec.add_zero]) ⟨hw, rfl⟩

theorem frame_evalO {u : MachineData} (hf : Mapped u.dmem fb 112) {o m : Nat} (h : o + m ≤ 112) :
    (Sym.load 0 o m).eval (envO fb w u) = BitVec.ofNat 64 (wordOf u.dmem (fb + BitVec.ofNat 64 o) m) :=
  Hrk.load_eval rfl ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf (o + i) (by omega), rfl⟩

/-- **A leaf is a place**: RSP `fb`, RBP `fb + 96`, RBX `w`, the frame and the word mapped. -/
theorem leaf_oat (hfn : NoWrap fb 112) (hwn : NoWrap w 4) (hap : Apart fb 112 w 4) {u : MachineState}
    (hf : Mapped u.data.dmem fb 112) (hw : Mapped u.data.dmem w 4) {S : SState} {st : MachineState}
    (hs : Match (envO fb w u.data) S st.data) (hsp : S.reg .rsp = some (.ptr 0 0))
    (hbp : S.reg .rbp = some (.ptr 0 96)) (hbx : S.reg .rbx = some (.ptr 1 0)) {j : Nat}
    (hpc : st.pc = Host.addrOf (k + j)) : OAt k fb w j st where
  pc := hpc
  rsp := (hs.regs .rsp _ hsp).trans (by
    show fb + BitVec.ofInt 64 0 = fb
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero])
  rbp := (hs.regs .rbp _ hbp).trans rfl
  rbx := (hs.regs .rbx _ hbx).trans (by
    show w + BitVec.ofInt 64 0 = w
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero])
  mapped := fun i hi ↦ hs.kept_ro (envO_wf hf hfn hw hwn hap).toWFRo _ (hf i hi)
  once := fun i hi ↦ hs.kept_ro (envO_wf hf hfn hw hwn hap).toWFRo _ (hw i hi)

/-- A register a leaf gives as the register .r'. at the start holds its value there. -/
theorem oReg {u : MachineData} {S : SState} {st : MachineData} (hs : Match (envO fb w u) S st) {r r' : Reg64}
    (h : S.reg r = some (.reg r')) : reg st r = reg u r' :=
  hs.regs r _ h

/-- A frame word a leaf wrote from a register `r`, as a register holds it. -/
theorem frW_reg {u : MachineData} {S : SState} {st : MachineData} (hs : Match (envO fb w u) S st) {o : Nat}
    {r : Reg64} (ho : o + 8 ≤ 112) (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg r, i)) :
    frW st.dmem fb o = reg u r := by
  unfold frW
  rw [(word_sym_at hs rfl ho hw).2]
  exact BitVec.ofNat_toNat _ _ |>.trans (BitVec.setWidth_eq _)

/-- A frame word a leaf did not write. -/
theorem frW_kept {u : MachineData} {S : SState} {st : MachineData} (hs : Match (envO fb w u) S st) {o : Nat}
    (ho : o + 8 ≤ 112) (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = none) : frW st.dmem fb o = frW u.dmem fb o := by
  unfold frW
  rw [word_kept_at hs rfl ho hw]

/-- The saved words of a leaf that wrote none of them. -/
theorem osaved_kept {u : MachineData} {S : SState} {st : MachineData} (hs : Match (envO fb w u) S st)
    {v : MachineData} (h : OSaved u.dmem fb v)
    (hw : ∀ o ∈ [56, 64, 72, 80, 88, 96], ∀ i < 8, findWrite 0 (o + i) S.mem = none) : OSaved st.dmem fb v :=
  have hk := fun o (ho : o ∈ [56, 64, 72, 80, 88, 96]) ↦ frW_kept hs (o := o)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega) (hw o ho)
  ⟨(hk 56 (by simp)).trans h.rbx, (hk 64 (by simp)).trans h.r12, (hk 72 (by simp)).trans h.r13,
    (hk 80 (by simp)).trans h.r14, (hk 88 (by simp)).trans h.r15, (hk 96 (by simp)).trans h.rbp⟩

/-- The `Once` word a leaf wrote, of a known value `c`. -/
theorem once_word {u : MachineData} {S : SState} {st : MachineData} (hs : Match (envO fb w u) S st) {v : Sym}
    {c : Nat} (hc : c < 256 ^ 4) (hv : v.eval (envO fb w u) = BitVec.ofNat 64 c)
    (hw : ∀ i < 4, findWrite 1 (0 + i) S.mem = some (v, i)) : WordAt st.dmem w 4 c := by
  have h := word_val_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) hc (by omega) hv hw
  rwa [BitVec.add_zero] at h

/-! ## The runs -/

variable (hp : Placed ProverX64V3Clmul.Isa.OnceCall.code k) (hfn : NoWrap fb 112) (hwn : NoWrap w 4)
  (hap : Apart fb 112 w 4)
include hp hfn hwn hap

/-- **The prologue** (0 → the GOT loads at 14): the callee-saved registers and RBP pushed (`OSaved`), the closure's
data (RSI) and vtable (RDX) stored at `fb + 24` and `fb + 16`; R12 the `Once` word, R13 `fb + 40`, R14 and R15 kept;
the word unchanged. -/
theorem oHead_run {u : MachineState} (hu : OEntry k fb w u) :
    Eventually (OAcc fb w) (fun st ↦ OAt k fb w 14 st ∧ OSaved st.data.dmem fb u.data ∧
      frW st.data.dmem fb 24 = reg u.data .rsi ∧ frW st.data.dmem fb 16 = reg u.data .rdx ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf u.data.dmem w 4) ∧ reg st.data .r13 = fb + 40#64 ∧
      reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = reg u.data .r15 ∧
      wordOf st.data.dmem w 4 = wordOf u.data.dmem w 4 ∧ st.data.df = u.data.df ∧
      frW st.data.dmem fb 104 = frW u.data.dmem fb 104) u :=
  owalk hp oHead hfn hwn hap hu.pc hu.mapped hu.once
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 104
      rw [hu.rsp]; rfl, by
      show reg u.data .rdi = w + BitVec.ofInt 64 0
      rw [hu.rdi, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial)
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_oat hfn hwn hap hu.mapped hu.once hs rfl rfl rfl hq,
      ⟨frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide),
        frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide)⟩,
      frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide),
      (hs.regs .r12 _ rfl).trans (once_evalO hu.once), (hs.regs .r13 _ rfl).trans rfl, hs.regs .r14 _ rfl,
      hs.regs .r15 _ rfl, by
        have := word_kept_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) (by decide)
        simpa using this, hs.df, frW_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After the GOT loads** (16 → the state's loop at 20): the jump; the registers other than `OAt`'s, the frame and
the word kept. -/
theorem oJmp_run {u : MachineState} (hu : OAt k fb w 16 u) {v : MachineData} (hsv : OSaved u.data.dmem fb v) :
    Eventually (OAcc fb w) (fun st ↦ OAt k fb w 20 st ∧ OSaved st.data.dmem fb v ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → reg st.data r = reg u.data r) ∧
      wordOf st.data.dmem w 4 = wordOf u.data.dmem w 4 ∧
      frW st.data.dmem fb 16 = frW u.data.dmem fb 16 ∧ frW st.data.dmem fb 24 = frW u.data.dmem fb 24 ∧
      st.data.df = u.data.df ∧ frW st.data.dmem fb 104 = frW u.data.dmem fb 104) u :=
  owalk hp oJmp hfn hwn hap hu.pc hu.mapped hu.once (oFr_match hu.rsp hu.rbp hu.rbx) ⟨trivial, trivial⟩
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_oat hfn hwn hap hu.mapped hu.once hs rfl rfl rfl hq,
      osaved_kept hs hsv (by decide), fun r h1 h2 h3 ↦ by
        cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact oReg hs rfl,
      by simpa using word_kept_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) (by decide),
      frW_kept hs (by omega) (by decide), frW_kept hs (by omega) (by decide), hs.df,
      frW_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **The state's `lock cmpxchgl`** (20, R12 and the `Once` word futex INCOMPLETE `3`): the word becomes RUNNING `1`
and the closure is called (76) with RSI the `OnceState` at `fb + 32` (its word `0`, its `poisoned` byte at
`fb + 36` `0`), RDI and RAX the frame's words at `fb + 24` and `fb + 16` (the closure's data and vtable); R12 to R15
and the saved words kept. -/
theorem oLoop_run {u : MachineState} (hu : OAt k fb w 20 u) (h12 : reg u.data .r12 = 3#64)
    (h3 : wordOf u.data.dmem w 4 = 3) {v : MachineData} (hsv : OSaved u.data.dmem fb v) :
    Eventually (OAcc fb w) (fun st ↦ OAt k fb w 76 st ∧ WordAt st.data.dmem w 4 1 ∧
      reg st.data .rsi = fb + 32#64 ∧ reg st.data .rdi = frW u.data.dmem fb 24 ∧
      reg st.data .rax = frW u.data.dmem fb 16 ∧ WordAt st.data.dmem (fb + 32#64) 4 0 ∧
      WordAt st.data.dmem (fb + 36#64) 1 0 ∧ OSaved st.data.dmem fb v ∧
      reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = reg u.data .r15 ∧ st.data.df = u.data.df ∧
      frW st.data.dmem fb 104 = frW u.data.dmem fb 104) u := by
  have hw1 : (envO fb w u.data).load 1 0 4 = 3#64 := by
    rw [show (envO fb w u.data).load 1 0 4 = (Sym.load 1 0 4).eval (envO fb w u.data) from rfl,
      once_evalO hu.once, h3]
  have hr12 : (envO fb w u.data).regs .r12 = 3#64 := h12
  refine owalk hp oLoop hfn hwn hap hu.pc hu.mapped hu.once (oFr_match hu.rsp hu.rbp hu.rbx)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_oat hfn hwn hap hu.mapped hu.once hs rfl rfl rfl hq,
        once_word hs (v := .bin .add .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 4)) (.lit 1))
          (by decide) (by simp only [Sym.eval, hr12]; decide) (by decide),
        (hs.regs .rsi _ rfl).trans rfl,
        (hs.regs .rdi _ rfl).trans (frame_evalO (o := 24) (m := 8) hu.mapped (by omega)),
        (hs.regs .rax _ rfl).trans (frame_evalO (o := 16) (m := 8) hu.mapped (by omega)),
        word_val_at hs (r := 0) (o := 32) (m := 4) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
          (by decide),
        word_val_at hs (r := 0) (o := 36) (m := 1)
          (v := .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 3)) (.lit 2)) (.lit 1)
            (.lit 0)) rfl (by omega) (by decide) (by decide) (by simp only [Sym.eval, SBool.eval, hr12]; decide)
          (by decide),
        osaved_kept hs hsv (by decide), hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, hs.regs .r14 _ rfl,
        hs.regs .r15 _ rfl, hs.df, frW_kept hs (by omega) (by decide)⟩,
      fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hr12, hw1] at hc <;> exact absurd hc (by decide)

/-- **After the closure** (77, the `OnceState` word at `fb + 32` `0`, the `Once` word RUNNING `1`): the `xchgl`
makes the word COMPLETE `0`; its old value `1` has no waiter's bit `4`, so no futex wake: to the return (95) with the
registers restored from the frame (`ORet`). -/
theorem oAfter_run {u : MachineState} (hu : OAt k fb w 77 u) (h0 : wordOf u.data.dmem (fb + 32#64) 4 = 0)
    (h1 : wordOf u.data.dmem w 4 = 1) :
    Eventually (OAcc fb w) (fun st ↦ ORet k fb w u.data st ∧ WordAt st.data.dmem w 4 0 ∧ st.data.df = u.data.df ∧
      frW st.data.dmem fb 104 = frW u.data.dmem fb 104) u := by
  have hw1 : (envO fb w u.data).load 1 0 4 = 1#64 := by
    rw [show (envO fb w u.data).load 1 0 4 = (Sym.load 1 0 4).eval (envO fb w u.data) from rfl,
      once_evalO hu.once, h1]
  refine owalk hp oAfter hfn hwn hap hu.pc hu.mapped hu.once (oFr_match hu.rsp hu.rbp hu.rbx)
    ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, (hs.regs .rsp _ rfl).trans rfl,
        (hs.regs .rbx _ rfl).trans (frame_evalO hu.mapped (by omega)),
        (hs.regs .r12 _ rfl).trans (frame_evalO hu.mapped (by omega)),
        (hs.regs .r13 _ rfl).trans (frame_evalO hu.mapped (by omega)),
        (hs.regs .r14 _ rfl).trans (frame_evalO hu.mapped (by omega)),
        (hs.regs .r15 _ rfl).trans (frame_evalO hu.mapped (by omega)),
        (hs.regs .rbp _ rfl).trans (frame_evalO hu.mapped (by omega)),
        fun i hi ↦ hs.kept_ro (envO_wf hu.mapped hfn hu.once hwn hap).toWFRo _ (hu.mapped i hi),
        fun i hi ↦ hs.kept_ro (envO_wf hu.mapped hfn hu.once hwn hap).toWFRo _ (hu.once i hi)⟩,
      once_word hs (v := .load 0 32 4) (by decide)
        (by rw [frame_evalO (o := 32) (m := 4) hu.mapped (by omega)]; simp [h0]) (by decide), hs.df,
      frW_kept hs (by omega) (by decide)⟩,
      fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  simp only [CondsOk, AllOf, SBool.eval, Sym.eval, hw1] at hc
  exact absurd hc (by decide)

end

/-! ## The `call_once_force` closure -/

section
variable [Host] {k : Nat} {cb a e vs h : BitVec 64}

/-- The closure's return address, loaded from its frame. -/
theorem frame_evalC {u : MachineData}
    (hm : AllOf (fun x : BitVec 64 × Nat ↦ Mapped u.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (cRegions cb a e vs h)) :
    (Sym.load 0 8 8).eval (envC cb a e vs h u) = BitVec.ofNat 64 (wordOf u.dmem (cb + 8#64) 8) :=
  Hrk.load_eval rfl ⟨fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (mem_of_allOf hm (by simp [cRegions])).1 (8 + i) (by omega), rfl⟩

omit [Host] in
theorem envC_wf {u : MachineData}
    (hm : AllOf (fun x : BitVec 64 × Nat ↦ Mapped u.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (cRegions cb a e vs h))
    (hap : (cRegions cb a e vs h).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) : (envC cb a e vs h u).WF :=
  Env.wf_of hm hap

omit [Host] in
theorem envC_in {u : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envC cb a e vs h u).regions[r]? = some (b, n) → ∀ i < n,
      CIn cb a e vs h (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  refine ⟨(b, n), List.mem_of_getElem? hb, inRange_ofNat hi ?_⟩
  match r, hb with
  | 0, hb | 1, hb | 2, hb | 3, hb | 4, hb => cases hb; simp
  | _ + 5, hb => simp at hb

/-- A known pointer in the closure's memory: the word at `b` is `x`. -/
theorem known_ptr {u : MachineData} {r r' o : Nat} {b x : BitVec 64}
    (hb : (envC cb a e vs h u).base r + BitVec.ofNat 64 o = b) (hx : (envC cb a e vs h u).base r' = x)
    (hw : WordAt u.dmem b 8 x.toNat) :
    ∀ i < 8, (envC cb a e vs h u).mem0.get? ((envC cb a e vs h u).base r + BitVec.ofNat 64 (o + i)) =
      some (byteOf ((Sym.ptr r' 0).eval (envC cb a e vs h u)) i) := fun i hi ↦ by
  rw [show (Sym.ptr r' 0).eval (envC cb a e vs h u) = x by
      show (envC cb a e vs h u).base r' + BitVec.ofInt 64 0 = x
      rw [hx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero],
    BitVec.ofNat_add, ← BitVec.add_assoc, hb, LibcWitness.byteOf_eq]
  exact hw.byte hi

/-- **The `call_once_force` closure** (entry → its return): it takes the `Option<Thread>` out of the value's slot at
`vs` (the environment's word 0) and stores it in the record's handle word at `h` (the environment's word 8); the
slot and the environment's word 0 become `0` (both `Option::take`). The two `unwrap_failed` calls are not reached: the
slot's address `vs` and its value are not `0`. RSP the return address's slot less 8 bytes above, RBX, RBP and R12 to
R15 kept. -/
theorem cWalk_run (hp : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code k)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + 0)) (hsp : rspOf u.data = cb + 8#64)
    (hdi : reg u.data .rdi = a)
    (hm : AllOf (fun x : BitVec 64 × Nat ↦ Mapped u.data.dmem x.1 x.2 ∧ NoWrap x.1 x.2) (cRegions cb a e vs h))
    (hap : (cRegions cb a e vs h).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2)
    (hae : WordAt u.data.dmem a 8 e.toNat) (hev : WordAt u.data.dmem e 8 vs.toNat)
    (heh : WordAt u.data.dmem (e + 8#64) 8 h.toNat) (hvs : vs ≠ 0) (hval : wordOf u.data.dmem vs 8 ≠ 0) :
    Eventually (CAcc cb a e vs h) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (cb + 8#64) 8)) ∧ rspOf st.data = cb + 16#64 ∧
      WordAt st.data.dmem h 8 (wordOf u.data.dmem vs 8) ∧ WordAt st.data.dmem vs 8 0 ∧
      WordAt st.data.dmem e 8 0 ∧ reg st.data .rbx = reg u.data .rbx ∧ reg st.data .rbp = reg u.data .rbp ∧
      reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = reg u.data .r15 ∧ st.data.df = u.data.df ∧
      ∀ x ∈ cRegions cb a e vs h, Mapped st.data.dmem x.1 x.2) u := by
  have hwf := envC_wf hm hap
  have hb3 : (envC cb a e vs h u.data).base 3 = vs := rfl
  have hl3 : (envC cb a e vs h u.data).load 3 0 8 = BitVec.ofNat 64 (wordOf u.data.dmem vs 8) :=
    Hrk.load_eval (r := 3) (off := 0) (by show vs + BitVec.ofNat 64 0 = vs; rw [BitVec.add_zero])
      ⟨(mem_of_allOf hm (show (vs, 8) ∈ cRegions cb a e vs h by simp)).1, rfl⟩
  have hi : Match (envC cb a e vs h u.data) (init [16, 8, 16, 8, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]) u.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨by
        show rspOf u.data = cb + BitVec.ofInt 64 8
        rw [hsp]; rfl, by
        show reg u.data .rdi = a + BitVec.ofInt 64 0
        rw [hdi, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hm0 : Match (envC cb a e vs h u.data) cEntry u.data :=
    ((hi.withKnownBytes
      (known_ptr (r := 1) (r' := 2) (o := 0) (by show a + BitVec.ofNat 64 0 = a; rw [BitVec.add_zero]) rfl
        hae)).withKnownBytes
      (known_ptr (r := 2) (r' := 3) (o := 0) (by show e + BitVec.ofNat 64 0 = e; rw [BitVec.add_zero]) rfl
        hev)).withKnownBytes
      (known_ptr (r := 2) (r' := 4) (o := 8) rfl rfl heh)
  refine walkOk hp cWalk hwf.toWFRo envC_in (fun r b n hb _ ↦ envC_in r b n hb) hpc hm0
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨?_, ?_, ?_, ?_, ?_,
      hs.regs .rbx _ rfl, hs.regs .rbp _ rfl, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, hs.regs .r14 _ rfl,
      hs.regs .r15 _ rfl, hs.df,
      fun x hx j hj ↦ hs.kept_ro hwf.toWFRo _ ((mem_of_allOf hm hx).1 j hj)⟩, trivial⟩
    (C := fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ hj ↦ codePc_of hp (by simp [startCodes]) hj) trivial
  · simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Bool.beq_eq_decide_eq, hb3]
      at hc
    exact (hvs hc).elim
  · simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Bool.beq_eq_decide_eq, hb3,
      hl3] at hc
    have h0 := congrArg BitVec.toNat hc.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using wordOf_lt_pow u.data.dmem vs 8)] at h0
    exact (hval h0).elim
  · exact hq.trans (congrArg Int64.ofBitVec (frame_evalC hm))
  · exact (hs.regs .rsp _ rfl).trans rfl
  · have hw := word_val_at hs (r := 4) (o := 0) (m := 8) (v := .load 3 0 8) rfl (by omega) (wordOf_lt_pow _ _ 8)
      (by simpa using wordOf_lt_pow u.data.dmem vs 8) hl3 (by decide)
    rwa [BitVec.add_zero] at hw
  · have hw := word_val_at hs (r := 3) (o := 0) (m := 8) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
      (by decide)
    rwa [BitVec.add_zero] at hw
  · have hw := word_val_at hs (r := 2) (o := 0) (m := 8) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
      (by decide)
    rwa [BitVec.add_zero] at hw

end

end

end ProverAsm.Threads.Start.Once
