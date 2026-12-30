module

public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecErrorResult2

/-!
# `drop_glue::<Result<(), ExecError>>` meets `ExecResultDropSpec` (x86-64)

`core::ptr::drop_glue::<Result<(), cpu::execute::ExecError>>`, ingested as
`Execute.ExecuteExecErrorResult2`, which `segments::run`'s merge calls (directives `3165`, `4793`)
on the errors of `Mem::spread` and `Mem::conflict`. From the assembly of `.Lfunc_begin504`: it
pushes RBX and reads the `Result` at RDI:

- `0`: the site's capacity (word `0`) zero, on to the fault (`12`, `.LBB504_3`);
- `5`: the capacity `-1`, the `Ok` niche, to the return (`20`, `.LBB504_5`);
- `7`, `10`: else the `Result` into RBX and `free` of the site's buffer (word `1`); `11`: RDI back;
- `12`: the fault's tag (the `u32` at `24`) other than `5` (`Fault::Witness`), to the return;
- `15`: the message's capacity (word `4`) zero, to the return;
- `17`: else a tail call of `free` on the message's buffer (word `5`); `20`: the return.

It frees `execResultFree`'s addresses in order. The proof uses `Shim.Drop.Run`'s frame (`Tail`,
`Tail.test`, `Tail.write`, `Tail.call`, `ret_done`, `free_done`) with the frame `tF` (one push), and
`DropGlue.RowSet`'s tests and block lemmas. RBP and R12 to R15 the drop never touches (`kR`).
-/

namespace ProverX64V3Clmul.DropGlue.ExecResult

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.DropGlue ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same tz cz vecFree_zero vecFree_ne wordOf_lt8 take_next
  take_all tz_eval cz_eval kept_of_same)
open ProverX64V3Clmul.Execute.ExecuteExecErrorResult2 (entryLabel label_3 label_5)

/-! ## The blocks -/

@[expose] public section

/-- The drop's frame: one push (RBX at `8`), no locals. -/
abbrev tF : Fr := ⟨8, 0, [(.rbx, 8)]⟩

/-- The function's code. -/
abbrev eCode : List Directive := ProverX64V3Clmul.Execute.ExecuteExecErrorResult2.code

/-- The `n` directives of the code from `a`. -/
def sl (a n : Nat) : List Directive := (eCode.drop a).take n

/-- The callee-saved registers the drop neither pushes nor writes. -/
abbrev kR : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- The entry: region 0 the frame, region 1 the `Result`, at RDI. -/
def eS : SState := init [24, 48] [(.rsp, .ptr 0 ((tF.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- The `Result` at RDI, `free`'s GOT slot (region 2). -/
def tS : SState :=
  (init [24, 48, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- The `Result` at RBX, `free`'s GOT slot (region 2). -/
def cS : SState :=
  (init [24, 48, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- No region but the frame. -/
def nS : SState := init [24] [(.rsp, .ptr 0 8)]

/-- `cmpq $-1, %rax`'s equality. -/
abbrev cOk : SBool := .cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615)

/-- `cmpl $5, 24(%rdi)`'s difference. -/
abbrev cTag : SBool := .not (.cmp .eq .W32 (.load 1 24 4) (.lit 5))

/-- **The blocks**, each's exit, writes and registers. -/
abbrev Chk : Prop :=
  eCode.length = 23 ∧ eCode[0]? = some (.label entryLabel) ∧ eCode[12]? = some (.label label_3) ∧
  eCode[20]? = some (.label label_5) ∧
  Runs (sl 0 5) eS (fun S' x ↦ x = .cond (tz 0) label_3 ∧
    (∀ x ∈ tF.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ tF.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rdi = some (.ptr 1 0) ∧ S'.reg .rax = some (.load 1 0 8) ∧
    ∀ r ∈ kR, S'.reg r = some (.reg r)) ∧
  Runs (sl 5 2) nS (fun S' x ↦ x = .cond cOk label_5 ∧ S'.mem = [] ∧ Same (.rsp :: .rdi :: kR) nS S') ∧
  Runs (sl 7 3) tS (fun S' x ↦ x = .fall ∧ S'.mem = [] ∧ Same (.rsp :: kR) tS S' ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sl 10 1) cS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps cS S' = true ∧ S'.reg .rdi = some (.reg .rdi)) ∧
  Runs (sl 11 1) cS (fun S' x ↦ x = .fall ∧ S'.mem = [] ∧ Same (.rsp :: kR) cS S' ∧
    S'.reg .rdi = some (.ptr 1 0)) ∧
  Runs (sl 12 3) tS (fun S' x ↦ x = .cond cTag label_5 ∧ S'.mem = [] ∧ Same (.rsp :: .rdi :: kR) tS S') ∧
  Runs (sl 15 2) tS (fun S' x ↦ x = .cond (cz 32) label_5 ∧ S'.mem = [] ∧
    Same (.rsp :: .rdi :: kR) tS S') ∧
  Runs (sl 17 3) tS (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 0 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ (∀ r ∈ kR, S'.reg r = some (.reg r)) ∧
    S'.reg .rdi = some (.load 1 40 8)) ∧
  Runs (sl 20 3) nS (fun S' x ↦ x = .ret (.load 0 (tF.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((tF.P + 8 + 8 : Nat) : Int)) ∧
    (∀ x ∈ tF.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ ∀ r ∈ kR, S'.reg r = some (.reg r))

end

public section

theorem blocks : Chk := by and_intros <;> decide +kernel

theorem sl_len {a n : Nat} (h : a + n ≤ eCode.length) : (sl a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem sl_in [Host] {k a n : Nat} (hp : Placed eCode k) (h : a + n ≤ eCode.length) (hn : 0 < n) :
    (sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sl a n).IsInfixAt eCode a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

/-! ## Words and tests -/

/-- An environment's load of the 4 bytes that hold the word `v`. -/
theorem load4_of_wordAt [Kraken.Labels] {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 4 v) :
    env.load r off 4 = BitVec.ofNat 64 v := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ← h.2, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A 4-byte word is below `2 ^ 32`. -/
theorem wordOf_lt4 (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 32 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append]
  have h : ∀ j, ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat < 256 := fun j ↦ UInt8.toNat_lt _
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

/-- `cmpq $-1` of a word: whether it is the `Ok` niche. -/
theorem cmpN_eval [Kraken.Labels] {env : Env} {x : Sym} {w : Nat} (hx : x.eval env = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) :
    (SBool.cmp .eq .W64 x (.lit 18446744073709551615)).eval env = decide (w = 18446744073709551615) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hx]
  by_cases h : w = 18446744073709551615
  · rw [h, beq_self_eq_true]
    exact (decide_eq_true rfl).symm
  · rw [decide_eq_false h]
    refine beq_false_of_ne fun e ↦ h ?_
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (show 18446744073709551615 < 2 ^ 64 by decide)] at this

/-- `cmpl $5` of a 4-byte word: whether it is `Fault::Witness`'s tag. -/
theorem cTag_eval [Kraken.Labels] {env : Env} {w : Nat} (hl : env.load 1 24 4 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 32) : cTag.eval env = !decide (w = 5) := by
  have e : (SBool.cmp .eq .W32 (.load 1 24 4) (.lit 5)).eval env = decide (w = 5) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hl]
    by_cases h : w = 5
    · subst h; rfl
    · rw [decide_eq_false h]
      refine beq_false_of_ne fun e ↦ h ?_
      have := congrArg BitVec.toNat e
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      have h1 : w % 2 ^ 64 = w :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by decide)))
      rw [h1, Nat.mod_eq_of_lt (show w < 2 ^ Width.W32.bits from hw)] at this
      exact this
  show (!(SBool.cmp .eq .W32 (.load 1 24 4) (.lit 5)).eval env) = _
  rw [e]

/-- The message's field `f` (the `String` at `32`), a word of the `Result`. -/
theorem fieldOf_msg (d : DataMem) (a : BitVec 64) (f : Nat) :
    fieldOf d (a + 32#64) f = wordOf d (a + BitVec.ofNat 64 (32 + 8 * f)) 8 := by
  rw [fieldOf, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat]

/-- The `Result`'s word `f`. -/
theorem fieldOf_res (d : DataMem) (a : BitVec 64) (f : Nat) :
    fieldOf d a f = wordOf d (a + BitVec.ofNat 64 (8 * f)) 8 := rfl

end

/-! ## The run -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData} {bl : List Blk}

/-- The `Result`'s region, the drop's one object. -/
abbrev oObj (m0 : MachineData) : List Blk := [(reg m0 .rdi, 48)]

/-- The environment of the `Result` and `free`'s GOT slot. -/
abbrev tEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (reg m0 .rdi, 48), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- The frame's environment. -/
abbrev nEnv [Kraken.Labels] (m0 m : MachineData) : Env := Env.ofMachine m [frm tF m0] (fun _ ↦ 0) 0

/-- The `Result`'s word `f`, as the drop read it at the entry. -/
abbrev fw (m0 : MachineData) (f : Nat) : Nat := fieldOf m0.dmem (reg m0 .rdi) f

/-- The fault's tag. -/
abbrev tag (m0 : MachineData) : Nat := wordOf m0.dmem (reg m0 .rdi + 24#64) 4

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, RBP and R12 to R15 the
entry's. -/
structure Inv (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (n : Nat)
    (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take n) st
  regs : ∀ r ∈ kR, st.data.regs.get64 r = m0.regs.get64 r

section
variable (V : Pre tF rt S σ (oObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem oObj_mem : (reg m0 .rdi, 48) ∈ oObj m0 := List.mem_singleton_self _

theorem tWithin {o n : Nat} (h : o + n ≤ 48) (hn : 0 < n) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) n (reg m0 .rdi) 48 :=
  within_add (V.obj _ oObj_mem).2.1 h hn

theorem got0 : ∀ i < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
    some (Sym.byteOf (Kraken.label! "free").toBitVec i) :=
  RowSet.bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1

/-- The `Result`'s environment is well formed. -/
theorem tEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) (ret : BitVec 64) :
    (tEnv m0 m ret).WF := by
  have hW : Within (reg m0 .rdi) 48 (reg m0 .rdi) 48 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := V.area_obj (st := ⟨m, 0⟩) hk oObj_mem hW (by decide)
  have hg := V.area_got (st := ⟨m, 0⟩) hk
  refine wf_of_list (fun x hx ↦ ?_)
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ho.1
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact ho.2
    · rw [List.mem_singleton] at he
      subst he
      exact hg.2
  · rw [List.mem_singleton] at he
    subst he
    exact V.apart_og oObj_mem hW (by simp)

/-- The frame's environment is well formed. -/
theorem nEnv_wf {m : MachineData} {d : List Blk} (hk : Left σ bl d m0 m.dmem) : (nEnv m0 m).WF :=
  wf_of_list (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩)
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

omit V in
theorem match_n {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) : Match (nEnv m0 m) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

omit V in
/-- `tS` or `cS` (the `Result` in `x`) describes a machine of the run. -/
theorem match_x {x : Reg64} {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 x = reg m0 .rdi)
    (hg : ∀ i < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i)) (ret : BitVec 64) :
    Match (tEnv m0 m ret) ((init [24, 48, 8] [(.rsp, .ptr 0 8), (x, .ptr 1 0)] [] []
      [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")) m := by
  have hm := match_ofMachine (m := m) (regions := [frm tF m0, (reg m0 .rdi, 48), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [24, 48, 8])
    (known := [(.rsp, .ptr 0 8), (x, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using hg i hi

section
variable {d : List Blk} {st : MachineState}

include P in
/-- The GOT slot of `free` at a state of the run. -/
theorem got_at (B : Tail tF rt S σ bl m0 mp d st) :
    ∀ i < 8, st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (B.get_got V P hi).trans ((got0 V) i hi)

include P in
/-- An 8-byte word of the `Result` at a state of the run: its entry value. -/
theorem tload_at (B : Tail tF rt S σ bl m0 mp d st) {o : Nat} (ho : o + 8 ≤ 48) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) := by
  have hW := (tWithin V) ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, B.wordOf_obj V P oObj_mem hW⟩
  exact (V.area_obj (B.kept P) oObj_mem hW (by decide)).1.1

include P in
/-- The fault's tag at a state of the run: its entry value. -/
theorem tag_at (B : Tail tF rt S σ bl m0 mp d st) (ret : BitVec 64) :
    (tEnv m0 st.data ret).load 1 24 4 = BitVec.ofNat 64 (tag m0) := by
  have hW := tWithin (o := 24) (n := 4) V (by decide) (by decide)
  refine load4_of_wordAt ⟨?_, B.wordOf_obj V P oObj_mem hW⟩
  exact (V.area_obj (B.kept P) oObj_mem hW (by decide)).1.1

end

omit [Host] V in
/-- Each callee-saved register at the end, from the invariant's. -/
theorem cover_of {st : MachineState} (h : ∀ r ∈ kR, st.data.regs.get64 r = m0.regs.get64 r)
    {Sx : SState} (hs : ∀ r ∈ kR, Sx.reg r = some (.reg r)) : Cover tF m0 st Sx := by
  refine Cover.of fun r hr ↦ ?_
  cases r <;> first
    | exact absurd hr (by decide)
    | exact .inl ⟨_, List.mem_cons_self⟩
    | exact .inr ⟨h _ (by simp), hs _ (by simp)⟩

end

/-! ## The paths -/

section
variable (hp : Placed eCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (oObj m0) bl m0) (P : Pushed tF rt S σ m0 mp)
  (haddrs : bl.map (·.1) = execResultFree m0.dmem (reg m0 .rdi))

include hp hdk V P in
/-- **The return** (`20`), every block given back. -/
theorem ret_spec {n : Nat} (hall : bl.take n = bl) (st : MachineState) (I : Inv rt S σ bl m0 mp n st)
    (hpc : st.pc = Host.addrOf (k + 20)) : Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, -, -, -, -, -, -, -, -, -, hret⟩ := blocks
  obtain ⟨SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hkR⟩ := hret
  have B := I.tail
  rw [hall] at B
  exact ret_done V P hdk B (rest := []) (sl_in hp (by omega) (by decide)) hxR (nEnv_wf V (B.kept P))
    (match_n B.rsp) hmemR hrspR hsvR (cover_of I.regs hkR) hpc

include hp hdk hfree hSf V P haddrs in
/-- **The fault** (`12`), the site's blocks `pre` given back, the `Result` at RDI: its message's
buffer given back if it is a `Witness` fault with one. -/
theorem fault_spec {pre : List (BitVec 64)}
    (hpre : execResultFree m0.dmem (reg m0 .rdi) =
      pre ++ (if tag m0 = 5 then vecFree m0.dmem (reg m0 .rdi + 32#64) else []))
    (st : MachineState) (I : Inv rt S σ bl m0 mp pre.length st)
    (hrdi : st.data.regs.get64 .rdi = reg m0 .rdi) (hpc : st.pc = Host.addrOf (k + 12)) :
    Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  obtain ⟨hlen, -, -, l20, -, -, -, -, -, htag, hcap, hcall, -⟩ := blocks
  have hall := take_all haddrs
  -- The tag's test (`12`).
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htag
  have hm := match_x (x := .rdi) I.tail.rsp hrdi (got_at V P I.tail) 0
  refine I.tail.test hdk (sl_in hp (by omega) (by decide)) hx (tEnv_wf V (I.tail.kept P) 0) hm rfl hmem
    (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ (Reg64.rsp :: .rdi :: kR), st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv rt S σ bl m0 mp pre.length st1 :=
    ⟨B1, fun r hr ↦ (kp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (I.regs r hr)⟩
  rw [cTag_eval (tag_at V P I.tail 0) (wordOf_lt4 _ _)] at hpc1
  by_cases ht : tag m0 = 5
  · -- `Fault::Witness`: the message's capacity's test (`15`).
    simp only [ht, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [sl_len (by omega)] at hpc1
    rw [ite_eq_left ht] at hpre
    obtain ⟨S2, x2, hx2, rfl, hmem2, hsame2⟩ := hcap
    have hm1' := match_x (x := .rdi) B1.rsp ((kp .rdi (by simp)).trans hrdi) (got_at V P B1) 0
    have hc32 : (tEnv m0 st1.data 0).load 1 32 8 =
        BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + 32#64) 0) := by
      rw [fieldOf_msg]
      exact tload_at V P B1 (o := 32 + 8 * 0) (by decide) 0
    refine B1.test hdk (sl_in hp (by omega) (by decide)) hx2 (tEnv_wf V (B1.kept P) 0) hm1' rfl hmem2
      (hsame2 .rsp (by simp)) (by rw [hpc1]) fun st2 B2 hm2 _ hpc2 ↦ ?_
    have kp2 : ∀ r ∈ (Reg64.rsp :: .rdi :: kR), st2.data.regs.get64 r = st1.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm1' hm2 hsame2 hr
    have I2 : Inv rt S σ bl m0 mp pre.length st2 :=
      ⟨B2, fun r hr ↦ (kp2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (I1.regs r hr)⟩
    rw [cz_eval hc32 (wordOf_lt8 _ _)] at hpc2
    by_cases hz : fieldOf m0.dmem (reg m0 .rdi + 32#64) 0 = 0
    · -- No message buffer: the return.
      simp only [hz, decide_true, ↓reduceIte] at hpc2
      rw [hpre, vecFree_zero hz, List.append_nil] at hall
      exact ret_spec hp hdk V P hall st2 I2 (by rw [hpc2]; exact hp.label l20)
    · -- The message's buffer given back by a tail call of `free` (`17`).
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
      rw [sl_len (by omega)] at hpc2
      rw [vecFree_ne hz] at hpre
      obtain ⟨b, -, -, hb1, hbt⟩ := take_next haddrs (pre := pre) (by rw [hpre])
      have hend : bl.take pre.length ++ [b] = bl := by
        rw [← hbt, ← hpre]
        exact take_all haddrs
      obtain ⟨SC, xC, hxC, rfl, hmemC, hrspC, hsvC, hkC, hrdiC⟩ := hcall
      have hm2' := match_x (x := .rdi) B2.rsp ((kp2 .rdi (by simp)).trans ((kp .rdi (by simp)).trans hrdi))
        (got_at V P B2) 0
      refine free_done V P hdk hSf hfree hend B2 (rest := [(reg m0 .rdi, 48), (gotAddr "free", 8)])
        (sl_in hp (by omega) (by decide)) hxC (tEnv_wf V (B2.kept P) 0) hm2' hmemC hrspC hsvC
        (cover_of I2.regs hkC) hrdiC ?_ (by rw [hpc2])
      show (tEnv m0 st2.data 0).load 1 40 8 = b.1
      rw [hb1, ptrOf, fieldOf_msg]
      exact tload_at V P B2 (o := 32 + 8 * 1) (by decide) 0
  · -- Another fault: the return.
    simp only [ht, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    rw [ite_eq_right ht, List.append_nil] at hpre
    rw [hpre] at hall
    exact ret_spec hp hdk V P hall st1 I1 (by rw [hpc1]; exact hp.label l20)

end

/-! ## The contract -/

section

/-- The drop's precondition from `ExecResultDropSpec`'s, its stack `S - 16` for `free`. -/
theorem pre_of {S : Nat} (hS : 16 ≤ S)
    (h : GluePre rt S σ [(reg m0 .rdi, 48)] (execResultFree m0.dmem (reg m0 .rdi)) [] bl m0) :
    Pre tF rt (S - 16) σ (oObj m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 16 + tF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
  obtain ⟨hmap, hnw, hown⟩ := hobj _ List.mem_cons_self
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  rw [List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, fun i hi ↦ by rw [eS]; exact hown i hi, hga _ List.mem_cons_self⟩

/-- **`drop_glue::<Result<(), ExecError>>` meets `ExecResultDropSpec`, the hole left alone**, placed at `k`,
using `free`'s contract with `Sf ≤ S - 16` bytes of stack. -/
theorem execResultDropH_spec (hp : Placed eCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 16 ≤ S) : GlueSpecH entryLabel 48 (fun _ _ ↦ True) execResultFree (fun _ _ ↦ []) rt S := by
  intro σ bl m0 ⟨_, hpre⟩
  have V := pre_of (by omega) hpre
  have haddrs : bl.map (·.1) = execResultFree m0.dmem (reg m0 .rdi) := hpre.2.2.2.2.1
  have hSf : Sf ≤ S - 16 := by omega
  have eSS : S - 16 + tF.P + 8 = S := by show S - 16 + 8 + 8 = S; omega
  obtain ⟨hlen, l0, l12, l20, hent, hok, hmov, hcall, hback, -⟩ := blocks
  rw [hp.label l0]
  refine Eventually.bind (?_ : Eventually (step1 Host.exe) (Done tF rt (S - 16) σ bl m0)
    ⟨m0, Host.addrOf (k + 0)⟩) fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost, hd.hole⟩
  -- The prologue (`0` to `5`): the push, the site's capacity's test.
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrdi1, hrax1, hkR1⟩ := hent
  let env0 : Env := Env.ofMachine m0 [frm tF m0, (reg m0 .rdi, 48)] (fun _ ↦ 0) 0
  have hT : Within (reg m0 .rdi) 48 (reg m0 .rdi) 48 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hTa := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) oObj_mem hT (by decide)
  have hW0 := V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) oObj_mem
    (tWithin (o := 0) (n := 8) V (by decide) (by decide)) (by decide)
  have hwf : env0.WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h), V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match env0 eS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, 48)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have e0 : env0.load 1 0 8 = BitVec.ofNat 64 (fw m0 0) :=
    LibcWitness.load_of_wordAt ⟨hW0.1.1, rfl⟩
  refine df_then hdk (exec_then (R := fun st ↦ Match env0 S1 st.data ∧
      PcOk env0 (.cond (tz 0) label_3) (Host.addrOf (k + 0 + (sl 0 5).length)) st)
    (sl_in hp (by omega) (by decide)) hx hwf (fun _ h ↦ by cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  have I0 : Inv rt (S - 16) σ bl m0 st1.data 0 st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      fun r hr ↦ by rw [hm1.regs r _ (hkR1 r hr)]; rfl⟩
  have erdi1 : st1.data.regs.get64 .rdi = reg m0 .rdi := by
    rw [hm1.regs .rdi _ hrdi1]; exact BitVec.add_zero _
  have erax1 : st1.data.regs.get64 .rax = BitVec.ofNat 64 (fw m0 0) := by
    rw [hm1.regs .rax _ hrax1]; exact e0
  simp only [PcOk] at hpc1
  rw [tz_eval e0 (wordOf_lt8 _ _), sl_len (by omega)] at hpc1
  have hfr : execResultFree m0.dmem (reg m0 .rdi) =
      (if fw m0 0 = 18446744073709551615 then [] else
        vecFree m0.dmem (reg m0 .rdi) ++
          (if tag m0 = 5 then vecFree m0.dmem (reg m0 .rdi + 32#64) else [])) := rfl
  by_cases hz : fw m0 0 = 0
  · -- No site buffer: the fault.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hpre' : execResultFree m0.dmem (reg m0 .rdi) =
        ([] : List (BitVec 64)) ++ (if tag m0 = 5 then vecFree m0.dmem (reg m0 .rdi + 32#64) else []) := by
      rw [hfr, ite_eq_right (by rw [hz]; decide), vecFree_zero hz, List.nil_append]
    exact fault_spec hp hdk hfree hSf V P haddrs hpre' st1 I0 erdi1 (by rw [hpc1]; exact hp.label l12)
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- The `Ok` niche's test (`5`).
  obtain ⟨S2, x2, hx2, rfl, hmem2, hsame2⟩ := hok
  have hmn := match_n (m0 := m0) I0.tail.rsp
  refine I0.tail.test hdk (sl_in hp (by omega) (by decide)) hx2 (nEnv_wf V (I0.tail.kept P)) hmn rfl hmem2
    (hsame2 .rsp (by simp)) (by rw [hpc1]) fun st2 B2 hm2 _ hpc2 ↦ ?_
  have kp2 : ∀ r ∈ (Reg64.rsp :: .rdi :: kR), st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hmn hm2 hsame2 hr
  have I2 : Inv rt (S - 16) σ bl m0 st1.data 0 st2 :=
    ⟨B2, fun r hr ↦ (kp2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (I0.regs r hr)⟩
  rw [cmpN_eval (x := .reg .rax) (by simp only [Sym.eval, Env.ofMachine_regs]; exact erax1)
    (wordOf_lt8 _ _)] at hpc2
  by_cases hn : fw m0 0 = 18446744073709551615
  all_goals have hn' : (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * 0)) 8 = 18446744073709551615) =
    (fw m0 0 = 18446744073709551615) := rfl
  · -- `Ok`: nothing to free.
    rw [ite_eq_left (decide_eq_true (hn'.mpr hn))] at hpc2
    have hall := take_all haddrs
    rw [hfr, ite_eq_left hn] at hall
    exact ret_spec hp hdk V P hall st2 I2 (by rw [hpc2]; exact hp.label l20)
  rw [ite_eq_right (fun h ↦ hn (hn' ▸ of_decide_eq_true h)), sl_len (by omega)] at hpc2
  -- The site's buffer given back (`7`, `10`), RDI back (`11`).
  have hpre' : execResultFree m0.dmem (reg m0 .rdi) =
      [ptrOf m0.dmem (reg m0 .rdi) 1] ++
        (if tag m0 = 5 then vecFree m0.dmem (reg m0 .rdi + 32#64) else []) := by
    rw [hfr, ite_eq_right hn, vecFree_ne hz]
  obtain ⟨b, r, hbe, hb1, hbt⟩ := take_next haddrs (pre := []) (x := ptrOf m0.dmem (reg m0 .rdi) 1)
    (by rw [hpre']; exact List.prefix_append _ _)
  obtain ⟨S3, x3, hx3, rfl, hmem3, hsame3, hrbx3, hrdi3⟩ := hmov
  have erdi2 : st2.data.regs.get64 .rdi = reg m0 .rdi := (kp2 .rdi (by simp)).trans erdi1
  have hm2' := match_x (x := .rdi) B2.rsp erdi2 (got_at V P B2) 0
  refine B2.write V P hdk (sl_in hp (by omega) (by decide)) hx3 (fun _ h ↦ by cases h)
    (tEnv_wf V (B2.kept P) 0) hm2' rfl rfl (fun w hw ↦ by rw [hmem3] at hw; cases hw)
    (hsame3 .rsp (by simp)) (by rw [hpc2]) fun st3 B3 hm3 _ hpc3 ↦ ?_
  have kp3 : ∀ r ∈ (Reg64.rsp :: kR), st3.data.regs.get64 r = st2.data.regs.get64 r :=
    fun r hr ↦ kept_of_same hm2' hm3 hsame3 hr
  have erbx3 : st3.data.regs.get64 .rbx = reg m0 .rdi := by
    rw [hm3.regs .rbx _ hrbx3]; exact BitVec.add_zero _
  have erdi3 : st3.data.regs.get64 .rdi = b.1 := by
    rw [hm3.regs .rdi _ hrdi3, hb1]
    exact tload_at V P B2 (o := 8 * 1) (by decide) 0
  simp only [PcOk] at hpc3
  rw [sl_len (by omega)] at hpc3
  obtain ⟨S4, x4, hx4, rfl, hmem4, hrsp4, hkeep4, hrdi4⟩ := hcall
  have hm3' := match_x (x := .rbx) (ret := (Host.addrOf (k + 10 + (sl 10 1).length)).toBitVec) B3.rsp erbx3
    (got_at V P B3)
  refine B3.call V P hdk hSf hfree (sl_in hp (by omega) (by decide)) hx4 (tEnv_wf V (B3.kept P) _) rfl
    hm3' rfl rfl hmem4 hrsp4 hkeep4 hrdi4 (by simp only [Sym.eval, Env.ofMachine_regs]; exact erdi3)
    hpc3 (r := r) ⟨[], by rw [List.append_nil]; exact hbe⟩ fun st4 B4 hpc4 hsv4 _ ↦ ?_
  have kc : ∀ q, calleeSaved q = true → st4.data.regs.get64 q = st3.data.regs.get64 q := hsv4
  obtain ⟨S5, x5, hx5, rfl, hmem5, hsame5, hrdi5⟩ := hback
  have erbx4 : st4.data.regs.get64 .rbx = reg m0 .rdi := (kc .rbx rfl).trans erbx3
  have hm4 := match_x (x := .rbx) B4.rsp erbx4 (got_at V P B4) 0
  refine B4.write V P hdk (sl_in hp (by omega) (by decide)) hx5 (fun _ h ↦ by cases h)
    (tEnv_wf V (B4.kept P) 0) hm4 rfl rfl (fun w hw ↦ by rw [hmem5] at hw; cases hw)
    (hsame5 .rsp (by simp)) (by rw [hpc4, sl_len (by omega)]) fun st5 B5 hm5 _ hpc5 ↦ ?_
  have kp5 : ∀ q ∈ (Reg64.rsp :: kR), st5.data.regs.get64 q = st4.data.regs.get64 q :=
    fun q hq ↦ kept_of_same hm4 hm5 hsame5 hq
  simp only [PcOk] at hpc5
  rw [sl_len (by omega)] at hpc5
  have hlen1 : ([] ++ [ptrOf m0.dmem (reg m0 .rdi) 1] : List (BitVec 64)).length = 1 := rfl
  rw [hlen1] at hbt
  refine fault_spec hp hdk hfree hSf V P haddrs (pre := [ptrOf m0.dmem (reg m0 .rdi) 1]) hpre' st5
    ⟨by rw [show [ptrOf m0.dmem (reg m0 .rdi) 1].length = 1 from rfl, hbt]; exact B5, fun q hq ↦ ?_⟩
    (by rw [hm5.regs .rdi _ hrdi5]; exact BitVec.add_zero _) hpc5
  have hcs : calleeSaved q = true := by
    simp only [kR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [kp5 q (List.mem_cons_of_mem _ hq), kc q hcs, kp3 q (List.mem_cons_of_mem _ hq),
    kp2 q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), I0.regs q hq]

/-- **`drop_glue::<Result<(), ExecError>>` meets `ExecResultDropSpec`.** -/
theorem execResultDrop_spec (hp : Placed eCode k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) :
    ExecResultDropSpec rt S :=
  (execResultDropH_spec hp hdk hfree hS).glue

end

end

#guard_axioms execResultDropH_spec
#guard_axioms execResultDrop_spec

end ProverX64V3Clmul.DropGlue.ExecResult
