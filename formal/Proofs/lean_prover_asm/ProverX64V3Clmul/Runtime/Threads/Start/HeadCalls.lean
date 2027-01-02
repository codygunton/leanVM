module

public import ProverX64V3Clmul.Runtime.Threads.Start.HeadSegs
public import ProverX64V3Clmul.Runtime.Threads.Start.OnceSegs
public import ProverAsm.Runtime.X64.PoolInit.Kit
import all ProverX64V3Clmul.Runtime.Threads.Start.Walks
import all ProverX64V3Clmul.Runtime.Threads.Start.HeadWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.Callees
import all ProverX64V3Clmul.Runtime.Threads.Start.CallSites

/-!
# The calls of the loop head's `Once` path (threads, a thread's start)

The pieces between the loop head's call of `OnceLock<Thread>::initialize` (250) and its return (251), beside
`Start/OnceSegs.lean`'s walks of futex `Once::call` and of the `call_once_force` closure:

- `iHead3_run`: `initialize` from its entry, the record's `Once` word `3`, to its call of `Once::call` (16): the
  closure's environment in its frame (at 16 the value's slot RSI, at 24 the record RDI), its data (at 8, the
  environment's address), RDI the `Once` word, RSI the data's address, RDX the handle closure's vtable;
- `iRet_run`, `iRet18_run`: after `Once::call` returns (17), the epilogue and the return;
- `oGot_run`: `Once::call`'s GOT loads of `syscall` (14, into R14) and `__errno_location` (15, into R15);
- `oCall76_run`: `Once::call`'s call of the closure through the handle closure's vtable (76), from the image
  (`ThreadImage`: the slot at 32 holds `handleClosureLabel`);
- `oRet95_run`: `Once::call`'s return.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- `initialize`'s environment: region 0 its frame (the 48 bytes at `fb`, the return address at 40), region 1 the
record's `Once` word at `w`. -/
abbrev envI (fb w : BitVec 64) (u : MachineData) : Env := Env.ofMachine u [(fb, 48), (w, 4)] (fun _ ↦ 0) 0

/-- `initialize`'s bytes: its frame and the `Once` word. -/
def IIn (fb w q : BitVec 64) : Prop := InRange fb 48 q ∨ InRange w 4 q

/-- The environment of `Once::call`'s call of the closure: its frame and the 8 bytes below (at `fb - 8`), the
vtable's slot (read only). -/
abbrev envV76 (fb sl : BitVec 64) (u : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine u [(fb - 8#64, 120), (sl, 8)] (fun _ ↦ 0) ret with
    roRegions := [1] }

end

public section

section
variable [Kraken.Labels]

/-- **Bytes a leaf did not write**, of any region `r` of a walk: the `m` bytes at `o`, none covered by a write of the
leaf, are the start's. -/
theorem bytes_kept_at {u : MachineData} {L : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineData} (hs : Match (Env.ofMachine u L vars ret) S st) {r : Nat} {a : BitVec 64}
    {n' o m : Nat} (hr : L[r]? = some (a, n')) (ho : o + m ≤ n') (hw : ∀ i < m, findWrite r (o + i) S.mem = none) :
    ∀ q, InRange (a + BitVec.ofNat 64 o) m q → st.dmem.get? q = u.dmem.get? q := by
  intro q hq
  obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
  rw [he, BitVec.add_assoc, ← BitVec.ofNat_add, hs.mem r a n' hr _ (by omega)]
  simp only [memByte, hw _ hlt]
  rfl

/-- **Bytes a leaf did not write**, of a region `r` of any walk's environment `E`: as in `E`'s memory. -/
theorem bytes_kept_env {E : Env} {S : SState} {st : MachineData} (hs : Match E S st) {r : Nat} {a : BitVec 64}
    {n' o m : Nat} (hr : E.regions[r]? = some (a, n')) (ho : o + m ≤ n')
    (hw : ∀ i < m, findWrite r (o + i) S.mem = none) :
    ∀ q, InRange (a + BitVec.ofNat 64 o) m q → st.dmem.get? q = E.mem0.get? q := by
  intro q hq
  obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
  rw [he, BitVec.add_assoc, ← BitVec.ofNat_add, hs.mem r a n' hr _ (by omega)]
  simp only [memByte, hw _ hlt]

end

/-- The loop head's call of `initialize` (250) ends at a `CallLeaf`. -/
theorem callLeaf_init250 : CallLeaf hdInit250.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

/-- `initialize`'s call of `Once::call` (16) ends at a `CallLeaf`. -/
theorem callLeaf_iCall16 : CallLeaf iCall16.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

section
variable [Host] {k : Nat}

/-- **`initialize` to its call of `Once::call`** (entry → 16), the `Once` word `3` (not complete): RDI the word,
RSI the frame's slot at 8, RDX the handle closure's vtable; the frame's words at 8 (the address of the one at 16),
16 (the value's slot, RSI at the entry) and 24 (the record, RDI at the entry); the callee-saved registers, DF, the
return address and the word kept. -/
theorem iHead3_run (hp : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code k) {fb w : BitVec 64}
    (hnw : NoWrap fb 48) (hwn : NoWrap w 4) (hap : Apart fb 48 w 4) {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 0)) (hrsp : rspOf u.data = fb + 40#64) (hrdi : reg u.data .rdi + 8#64 = w)
    (hf : Mapped u.data.dmem fb 48) (h3 : WordAt u.data.dmem w 4 3) :
    Eventually (fun s P ↦ step1Acc (IIn fb w) (IIn fb w) Host.exe s P ∧ CodePc s.pc) (fun st ↦
      st.pc = Host.addrOf (k + 16) ∧ rspOf st.data = fb ∧ reg st.data .rdi = w ∧
      reg st.data .rsi = fb + BitVec.ofNat 64 8 ∧ reg st.data .rdx = (Kraken.label! handleVtableLabel).toBitVec ∧
      (∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rax → r ≠ .rcx → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 8) 8 (fb + BitVec.ofNat 64 16).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 16) 8 (reg u.data .rsi).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 24) 8 (reg u.data .rdi).toNat ∧
      WordAt st.data.dmem w 4 3 ∧ Mapped st.data.dmem fb 48 ∧ FrKept fb 40 8 u.data st.data) u := by
  have hw : Mapped u.data.dmem w 4 := h3.1
  have hwf : (envI fb w u.data).WF := Env.wf_of ⟨⟨hf, hnw⟩, ⟨hw, hwn⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envI fb w u.data).regions[r]? = some (b, n) → ∀ i < n,
      IIn fb w (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
    | _ + 2, hb => simp at hb
  have h8 : (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 := by decide
  have hm0 : Match (envI fb w u.data) Callees.iEntry u.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 40
      rw [hrsp]; rfl, by
      show reg u.data .rdi = w + BitVec.ofInt 64 (-8)
      rw [← hrdi, BitVec.add_assoc, h8, BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hm : Match (envI fb w u.data) iEntry3 u.data := hm0.withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (x := 3) (show WordAt u.data.dmem (w + 0#64) 4 3 by
      rw [BitVec.add_zero]; exact h3) (by decide) rfl)
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (envI fb w u.data) = fb + BitVec.ofNat 64 o := fun o ↦ by
    show fb + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  refine walkOk (C := (· ∉ Callees.iCuts)) hp iHead3 hwf.toWFRo hin (fun r b n h _ ↦ hin r b n h) hpc hm
    ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨hq, ?_, ?_, (hs.regs .rsi _ rfl).trans (hptr 8),
      (hs.regs .rdx _ rfl).trans rfl,
      fun r h1 h2 h3 h4 h5 h6 ↦ hs.regs r (.reg r) (by
        cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
          exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6),
      hs.df, ?_, word_sym_at hs (r := 0) (a := fb) rfl (o := 16) (by omega) (v := .reg .rsi) (by decide), ?_,
      ?_,
      fun i hi ↦ hs.kept_ro hwf.toWFRo _ (hf i hi),
      bytes_kept_at hs (r := 0) rfl (o := 40) (m := 8) (by omega) (by decide)⟩, trivial⟩ (fun _ h ↦ h)
    (fun _ _ hj ↦ codePc_of hp (by simp [startCodes]) hj) (by decide)
  · exact (hs.regs .rsp _ rfl).trans ((hptr 0).trans (by rw [BitVec.add_zero]))
  · exact (hs.regs .rdi _ rfl).trans (by
      show w + BitVec.ofInt 64 0 = w
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero])
  · have h := word_sym_at hs (r := 0) (a := fb) rfl (o := 8) (by omega) (v := .ptr 0 16) (by decide)
    rwa [show (Sym.ptr 0 16).eval (envI fb w u.data) = fb + BitVec.ofNat 64 16 from hptr 16] at h
  · have h := word_sym_at hs (r := 0) (a := fb) rfl (o := 24) (by omega) (v := .ptr 1 (-8)) (by decide)
    rwa [show (Sym.ptr 1 (-8)).eval (envI fb w u.data) = reg u.data .rdi by
      show w + BitVec.ofInt 64 (-8) = _
      rw [← hrdi, BitVec.add_assoc, h8, BitVec.add_zero]] at h
  · have h := word_kept_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact ⟨fun i hi ↦ hs.kept_ro hwf.toWFRo _ (hw i hi), h.trans h3.2⟩

/-- **`initialize` after `Once::call`** (17 → its return at 18), RSP the frame's base: the frame popped, no register
but RSP changed. -/
theorem iRet_run (hp : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code k) {fb : BitVec 64}
    (hnw : fb.toNat + 48 ≤ 2 ^ 64) {u : MachineState} (hpc : u.pc = Host.addrOf (k + 17))
    (hrsp : rspOf u.data = fb) (hf : Mapped u.data.dmem fb 48) :
    Eventually (FAcc fb 48) (fun st ↦ st.pc = Host.addrOf (k + 18) ∧ rspOf st.data = fb + BitVec.ofNat 64 40 ∧
      (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧ Mapped st.data.dmem fb 48 ∧
      FrKept fb 0 48 u.data st.data) u :=
  fwalk (ret := 0) hp Callees.iRet hnw hpc hf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 0
      rw [hrsp, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial)
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq, leaf_ptr (o := 40) hs rfl,
      fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
      leaf_mapped hnw hf hs, leaf_bytes_kept hs (o := 0) (m := 48) (by omega) (by decide)⟩, trivial⟩

/-- **`initialize`'s return** (18, RSP the return address's slot `fb + 40`): to the return address, RSP `fb + 48`. -/
theorem iRet18_run (hp : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code k) {fb : BitVec 64}
    (hnw : fb.toNat + 48 ≤ 2 ^ 64) {u : MachineState} (hpc : u.pc = Host.addrOf (k + 18))
    (hrsp : rspOf u.data = fb + 40#64) (hf : Mapped u.data.dmem fb 48) :
    Eventually (FAcc fb 48) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (fb + BitVec.ofNat 64 40) 8)) ∧
      rspOf st.data = fb + BitVec.ofNat 64 48 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ Mapped st.data.dmem fb 48) u :=
  fwalk (ret := 0) hp iRet18 hnw hpc hf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 40
      rw [hrsp]; rfl, trivial⟩ trivial trivial trivial)
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq.trans (congrArg Int64.ofBitVec (load_frame hf (by omega))),
      leaf_ptr hs rfl, fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
      leaf_mapped hnw hf hs⟩, trivial⟩

/-- **`Once::call`'s return** (95, RSP the return address's slot `fb + 104`): to the return address, RSP
`fb + 112`. -/
theorem oRet95_run (hp : Placed ProverX64V3Clmul.Isa.OnceCall.code k) {fb : BitVec 64}
    (hnw : fb.toNat + 112 ≤ 2 ^ 64) {u : MachineState} (hpc : u.pc = Host.addrOf (k + 95))
    (hrsp : rspOf u.data = fb + 104#64) (hf : Mapped u.data.dmem fb 112) :
    Eventually (FAcc fb 112) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (fb + BitVec.ofNat 64 104) 8)) ∧
      rspOf st.data = fb + BitVec.ofNat 64 112 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ Mapped st.data.dmem fb 112) u :=
  fwalk (ret := 0) hp oRet95 hnw hpc hf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 104
      rw [hrsp]; rfl, trivial⟩ trivial trivial trivial)
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq.trans (congrArg Int64.ofBitVec (load_frame hf (by omega))),
      leaf_ptr hs rfl, fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
      leaf_mapped hnw hf hs⟩, trivial⟩

/-- **`Once::call`'s GOT loads** (14 `syscall` into R14, 15 `__errno_location` into R15), from the slot holding the
function's address: the register holds it, every other register kept, reading the slot only, no byte changed. -/
theorem oGot_run (hp : Placed ProverX64V3Clmul.Isa.OnceCall.code k) {j : Nat} {l : Label} {rd : Reg64}
    (hj : (j = 14 ∧ l = "syscall" ∧ rd = .r14) ∨ (j = 15 ∧ l = "__errno_location" ∧ rd = .r15))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hf : Mapped u.data.dmem (gotAddr l) 8) (hnw : NoWrap (gotAddr l) 8) :
    Eventually (fun s P ↦ step1Acc (InRange (gotAddr l) 8) (fun _ ↦ False) Host.exe s P ∧ CodePc s.pc) (fun st ↦
      st.pc = Host.addrOf (k + (j + 1)) ∧ reg st.data rd = (Kraken.label! l).toBitVec ∧
      (∀ r, r ≠ rd → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u := by
  have hm0 : Match (envR (gotAddr l) 8 u.data) ({ init [8] [] [] [] [(.label (l ++ "@GOTPCREL"), 0, 0)] with
      roRegions := [0] }) u.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show (Kraken.label! (l ++ "@GOTPCREL")).toBitVec = gotAddr l + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]; rfl, trivial⟩
  have hm : Match (envR (gotAddr l) 8 u.data) (hGot l) u.data := hm0.withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (x := (Kraken.label! l).toBitVec.toNat)
      (show WordAt u.data.dmem (gotAddr l + 0#64) 8 _ by rw [BitVec.add_zero]; exact hslot) (by decide)
      (by simp [Sym.eval]))
  have hw : ∃ S', run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [j + 1] j
      (hGot l) = some [⟨[], S', .at (j + 1)⟩] ∧ S'.reg rd = some (.label l) ∧
      ∀ r, r ≠ rd → S'.reg r = some (.reg r) := by
    rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, oGot14, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩
    · exact ⟨_, oGot15, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩
  obtain ⟨S', hrun, hd, hrest⟩ := hw
  exact (acc_oneOk hp hrun (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc hm
    (fun _ _ hl ↦ codePc_of hp (by simp [startCodes]) hl) (by simp)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', (hs.regs rd _ hd).trans (by simp [Sym.eval]),
      fun r hr ↦ hs.regs r (.reg r) (hrest r hr), hs.df, fun q ↦ hso q id⟩

/-- **`Once::call`'s call of the closure** (76, `callq *32(%rax)`, RAX the handle closure's vtable, whose slot at 32,
`sl`, holds the closure, `ThreadImage`): one step that reads the slot and the frame (the 120 bytes 8 below RSP `fb`)
and writes only the frame, to the closure's entry with the return address 77 pushed, RSP 8 lower, every other
register and DF kept, the frame still mapped. -/
theorem oCall76_run (hp : Placed ProverX64V3Clmul.Isa.OnceCall.code k) {fb sl : BitVec 64} {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 76)) (hrsp : rspOf u.data = fb) (hax : reg u.data .rax + 32#64 = sl)
    (hslot : WordAt u.data.dmem sl 8 (addrOf handleClosureLabel).toNat) (hvn : NoWrap sl 8)
    (hfm : Mapped u.data.dmem (fb - 8#64) 120) (hfn : NoWrap (fb - 8#64) 120) (hfv : Apart (fb - 8#64) 120 sl 8) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange (fb - 8#64) 120 q ∨ InRange sl 8 q) (InRange (fb - 8#64) 120)
        Host.exe s P ∧ CodePc s.pc)
      (fun st ↦ st.pc = Kraken.label! handleClosureLabel ∧ retOf st.data = Host.addrOf (k + 77) ∧
        rspOf st.data = fb - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
        st.data.df = u.data.df ∧ Mapped st.data.dmem (fb - 8#64) 120 ∧
        ∀ q, InRange fb 112 q → st.data.dmem.get? q = u.data.dmem.get? q) u := by
  have hwf : (envV76 fb sl u.data (Host.addrOf (k + 77)).toBitVec).WFRo :=
    Env.wf_of_ro ⟨⟨hfm, hfn⟩, ⟨hslot.1, hvn⟩, trivial⟩ fun r r' b b' n n' hro hne hb hb' ↦ by
      match r, r', hb, hb' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, hb, hb' => cases hb; cases hb'; exact hfv
      | 0, _ + 2, _, hb' => simp at hb'
      | 1, _, _, _ => exact absurd (List.mem_singleton_self 1) hro
      | _ + 2, _, hb, _ => simp at hb
  have hm0 : Match (envV76 fb sl u.data (Host.addrOf (k + 77)).toBitVec)
      ({ init [120, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 (-32))] with roRegions := [1] }) u.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show rspOf u.data = fb - 8#64 + BitVec.ofInt 64 8
          rw [hrsp, show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel],
        by show reg u.data .rax = sl + BitVec.ofInt 64 (-32)
           rw [← hax, BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofInt 64 (-32) = 0#64 by decide,
             BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hs0 : WordAt (envV76 fb sl u.data (Host.addrOf (k + 77)).toBitVec).mem0
      ((envV76 fb sl u.data (Host.addrOf (k + 77)).toBitVec).base 1 + BitVec.ofNat 64 0) 8
      (addrOf handleClosureLabel).toNat := by
    show WordAt u.data.dmem (sl + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hslot
  have hm : Match (envV76 fb sl u.data (Host.addrOf (k + 77)).toBitVec) oVtCall u.data :=
    hm0.withKnownBytes (ProverAsm.Runtime.X64.PoolInit.known_word hs0 (by decide) (by simp [Sym.eval, addrOf]))
  have hsp : oCall76.S0.reg .rsp = some (.ptr 0 0) := rfl
  have hrest : ∀ r, r ≠ .rsp → oCall76.S0.reg r = oVtCall.reg r := fun r hr ↦ by
    cases r <;> first | rfl | exact absurd rfl hr
  refine walkOk (C := (· ∉ [77])) hp oCall76 hwf (fun r b n hb i hi ↦ ?_) (fun r b n hb hro i hi ↦ ?_) hpc hm
    ⟨rfl, trivial⟩ ⟨fun st ⟨hs, _, hq1, hq2⟩ ↦ .done _ ⟨hq1, hq2, ?_, fun r hr ↦ ?_, hs.df,
      fun j hj ↦ hs.kept_ro hwf _ (hfm j hj), fun q hq ↦ bytes_kept_env hs (r := 0) rfl (o := 8) (m := 112)
        (by omega) (by decide) q (by rw [show fb - 8#64 + BitVec.ofNat 64 8 = fb by bv_omega]; exact hq)⟩,
      trivial⟩ (fun _ h ↦ h)
    (fun _ _ hl ↦ codePc_of hp (by simp [startCodes]) hl) (by decide)
  · match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
    | _ + 2, hb => simp at hb
  · match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
    | 1, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, hb => simp at hb
  · refine (hs.regs .rsp _ hsp).trans ?_
    show fb - 8#64 + BitVec.ofInt 64 0 = fb - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · obtain ⟨v, hv⟩ : ∃ v, oVtCall.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    exact (hs.regs r v ((hrest r hr).trans hv)).trans (hm.regs r v hv).symm

end

end

end ProverAsm.Threads.Start
