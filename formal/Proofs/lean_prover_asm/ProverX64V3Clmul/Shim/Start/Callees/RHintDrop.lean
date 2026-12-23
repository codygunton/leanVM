module

public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Shim.Drop.Hints.Elem
public meta import ProverX64V3Clmul.Shim.Drop.Env
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintRHint
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintRHint
public import ProverAsm.Heavy

/-!
# `drop_glue::<RHint>` meets `RHintDropSpec`

`drop_glue::<isa::RHint>` (`Isa.IsaRHintRHint`) pushes nothing (`rF`). `b0` reads the tag (`u32`
at `0`) and jumps through `.LJTI12_0` (`jt_target`): `Print` (`15`) to `b4`, its `String` at `8`;
`AllocArm`, `WitnessStack`, `WitnessHeap` (`4`, `6`, `7`) to `b2`, the `Vec` at `16`; the others to
`b1`, the return. `b2` and `b4` test the capacity: zero returns (`b3`, `b1`), else `b5` tail-calls
`free` on the buffer (the word after the capacity).

`rhint_run` is the drop in `Run`'s form (`Pre`, `Post`), the form `Tail.callDrop` takes from a
`Vec<RHint>`'s drop; `rhintDrop_spec` is `RHintDropSpec`.
-/

namespace ProverX64V3Clmul.Shim.Start.RHintDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintRHint
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.DecodeOp (u32At)

@[expose] public section

/-- The drop's frame: no push, no local. -/
abbrev rF : Fr := ⟨0, 0, []⟩

/-- The jump table `.LJTI12_0`. -/
abbrev jtA [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LJTI12_0").toBitVec

/-- `free`'s GOT slot. -/
abbrev got [Kraken.Labels] : Blk := (gotAddr "free", 8)

/-- The drop's objects: the `RHint`'s 40 bytes and the jump table. -/
abbrev objs [Kraken.Labels] (e : BitVec 64) : List Blk := [(e, 40), (jtA, 64)]

/-- The regions after the frame: the `RHint`, the jump table, `free`'s GOT slot. -/
abbrev R [Kraken.Labels] (e : BitVec 64) : List Blk := [(e, 40), (jtA, 64), got]

/-- The entry's state: region 1 the `RHint` at RDI, its tag below 16; region 2 the jump table;
region 3 `free`'s GOT slot. -/
def eS : SState :=
  (init [16, 40, 64, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)] [(".LJTI12_0", 2)]
    [(.load 1 0 4, 16)] [(.label "free@GOTPCREL", 3, 0)]).withKnownBytes 3 0 8 (.label "free")

/-- The frame alone. -/
def nS : SState := frS 16

/-- The jump's target: the table plus its sign-extended entry at the tag. -/
abbrev jtTarget : Sym :=
  .bin .add .W64 (.ptr 2 0) (.un (.sext .W32) .W64 (.loadx 2 0 (.bin .mul .W64 (.load 1 0 4) (.lit 4)) 4))

/-- The test of the word at `o` of region `r` against zero. -/
abbrev cz (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The callee-saved registers. -/
abbrev csl : List Reg64 := [.rbx, .r12, .r13, .r14, .r15, .rbp]

end

set_option Elab.async false

sym_part q0 := exec b0.dropLast eS
sym_part q1 := exec b1 nS
sym_part q2 := exec b2 eS
sym_part q3 := exec b3 nS
sym_part q4 := exec b4 eS
sym_part q5a := exec b5 q2.out
sym_part q5b := exec b5 q4.out

public section

theorem q0_exit : q0.exit = .fall := by decide +kernel
theorem q0_mem : q0.out.mem = [] := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = eS.reg .rsp ∧ q0.out.reg .rdi = eS.reg .rdi ∧
    ∀ r ∈ csl, q0.out.reg r = some (.reg r) := by decide +kernel
theorem q0_jmp : stepJmpVal ⸨dir| jmp *%rax⸩ q0.out = some jtTarget := by decide +kernel
theorem b0_ne : b0.dropLast ≠ [] := by decide +kernel
theorem b0_last : b0.drop b0.dropLast.length = [⸨dir| jmp *%rax⸩] := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 (rF.P + 8) 8) := by decide +kernel
theorem q1_facts : q1.out.mem = [] ∧ q1.out.reg .rsp = some (.ptr 0 ((rF.P + 8 + 8 : Nat) : Int)) ∧
    ∀ r ∈ csl, q1.out.reg r = some (.reg r) := by decide +kernel

theorem q2_exit : q2.exit = .cond (.not (cz 1 16)) label_4 := by decide +kernel
theorem q2_facts : q2.out.mem = [] ∧ q2.out.reg .rsp = eS.reg .rsp ∧ ∀ r ∈ csl, q2.out.reg r = some (.reg r) := by
  decide +kernel
theorem q3_exit : q3.exit = .jump label_2 := by decide +kernel
theorem q3_facts : q3.out.mem = [] ∧ q3.out.reg .rsp = nS.reg .rsp ∧ ∀ r ∈ csl, q3.out.reg r = some (.reg r) := by
  decide +kernel
theorem q4_exit : q4.exit = .cond (cz 1 8) label_2 := by decide +kernel
theorem q4_facts : q4.out.mem = [] ∧ q4.out.reg .rsp = eS.reg .rsp ∧ ∀ r ∈ csl, q4.out.reg r = some (.reg r) := by
  decide +kernel
theorem q5a_exit : q5a.exit = .jump "free" := by decide +kernel
theorem q5a_facts : q5a.out.mem = [] ∧ q5a.out.reg .rsp = some (.ptr 0 ((rF.P + 8 + 0 : Nat) : Int)) ∧
    q5a.out.reg .rdi = some (.load 1 24 8) ∧ ∀ r ∈ csl, q5a.out.reg r = some (.reg r) := by decide +kernel
theorem q5b_exit : q5b.exit = .jump "free" := by decide +kernel
theorem q5b_facts : q5b.out.mem = [] ∧ q5b.out.reg .rsp = some (.ptr 0 ((rF.P + 8 + 0 : Nat) : Int)) ∧
    q5b.out.reg .rdi = some (.load 1 16 8) ∧ ∀ r ∈ csl, q5b.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b4Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b1Offset := by decide +kernel
theorem label_3_eq : label_3Offset = b2Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b5Offset := by decide +kernel

/-- The jump table's targets, by class of tag. -/
theorem jt_label {j : Nat} (hj : j < 16) :
    rhintDropJt[j]'(by simp [rhintDropJt]; omega) =
      if j = 15 then label_1 else if j = 4 ∨ j = 6 ∨ j = 7 then label_3 else label_2 := by
  interval_cases j <;> rfl

/-- The callee-saved registers are `csl`'s. -/
theorem cs_mem {r : Reg64} (h : calleeSaved r = true) : r ∈ csl := by
  cases r <;> simp_all [calleeSaved]

/-- A word `o` bytes into the `RHint`. -/
theorem word_off (d : DataMem) (e : BitVec 64) (o j : Nat) :
    fieldOf d (e + BitVec.ofNat 64 o) j = wordOf d (e + BitVec.ofNat 64 (o + 8 * j)) 8 := by
  unfold fieldOf
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- What the `RHint` at `e` frees, by its tag. -/
theorem rhintFree_eq (d : DataMem) (e : BitVec 64) :
    rhintFree d e =
      if u32At d e 0 = 15 then vecFree d (e + BitVec.ofNat 64 8)
      else if u32At d e 0 = 4 ∨ u32At d e 0 = 6 ∨ u32At d e 0 = 7 then vecFree d (e + BitVec.ofNat 64 16)
      else [] := by
  unfold rhintFree
  split <;> simp_all <;> rfl

end

/-! ## The run -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {e : BitVec 64} {all : List Blk}
  {m0 : MachineData}

public section

/-- No push: the entry is after the prologue. -/
theorem pushed (V : Pre rF rt S σ (objs e) all m0) : Pushed rF rt S σ m0 m0 :=
  ⟨by simp, fun _ h ↦ h, SameOutside.refl _ _, fun _ h ↦ by cases h, V.pre⟩

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem got_byte (V : Pre rF rt S σ (objs e) all m0) {d : List Blk} {st : MachineState}
    (T : Tail rF rt S σ all m0 m0 d st) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j) := by
  rw [T.get_got V (pushed V) hj]
  obtain ⟨hm, hw⟩ := (V.pre.2.2.2.2.1.1 "free" (by decide)).1
  rw [get?_of_wordOf hm hj, hw, LibcWitness.byteOf_eq]

/-- The environment of the blocks that read the `RHint`: well formed. -/
theorem wfR (V : Pre rF rt S σ (objs e) all m0) {m : MachineData} (hk : Kept m0.dmem m.dmem)
    (ret : BitVec 64) : (FE rF m0 m (R e) ret).WF := by
  have hpw := List.pairwise_pair.mp V.objsApart
  exact wf3 ⟨V.frm_mapped hk, V.frm_noWrap⟩
    (V.area_obj hk (o := (e, 40)) (by simp) within_self (by decide))
    (V.area_obj hk (o := (jtA, 64)) (by simp) within_self (by decide)) (V.area_got hk) hpw
    (apart_symm (V.got_obj (o := (e, 40)) (by simp) (by decide)))
    (apart_symm (V.got_obj (o := (jtA, 64)) (by simp) (by decide)))

/-- The frame alone: well formed. -/
theorem wfN (V : Pre rF rt S σ (objs e) all m0) {m : MachineData} (hk : Kept m0.dmem m.dmem)
    (ret : BitVec 64) : (FE rF m0 m [] ret).WF :=
  wf0 ⟨V.frm_mapped hk, V.frm_noWrap⟩

omit [Host] in
/-- `eS` at a state with RSP the entry's, RDI the `RHint`, its tag below 16, `free`'s GOT slot. -/
theorem m_e [Kraken.Labels] {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 rF.P)
    (hdi : reg m .rdi = e) (htag : wordOf m.dmem e 4 < 16)
    (hg : ∀ j < 8, m.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (byteOf (Kraken.label! "free").toBitVec j)) (ret : BitVec 64) :
    Match (FE rF m0 m (R e) ret) eS m :=
  m_got ret (r := 2) (match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hr.trans frm8.symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ ⟨rfl, trivial⟩
    ⟨by
      show ((FE rF m0 m _ ret).load 1 0 4).toNat < 16
      rw [load_rest (r := 0) rfl, BitVec.toNat_ofNat]
      simp only [BitVec.add_zero]
      have := Hints.wordOf_lt m.dmem e 4
      rw [Nat.mod_eq_of_lt (by omega)]
      exact htag, trivial⟩
    ⟨(BitVec.add_zero _).symm, trivial⟩) rfl hg

omit [Host] in
/-- `nS` at a state with RSP the entry's. -/
theorem m_n [Kraken.Labels] {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 rF.P)
    (ret : BitVec 64) : Match (FE rF m0 m [] ret) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

/-- **The jump table's target**: at the `RHint` `e` whose tag is `w`, the jump goes to `w`'s
target. -/
theorem jt_target {m : MachineData} {ret : BitVec 64} {w : Nat} (hw : w < 16)
    (hjt : RelJtAt m.dmem ".LJTI12_0" rhintDropJt) (htag : wordOf m.dmem e 4 = w) :
    Int64.ofBitVec (jtTarget.eval (FE rF m0 m (R e) ret)) =
      Kraken.label! (rhintDropJt[w]'(by simp [rhintDropJt]; omega)) := by
  obtain ⟨-, -, hj⟩ := hjt
  obtain ⟨v, hbytes, hv⟩ := hj w (by simp [rhintDropJt]; omega)
  have hidx : ((Sym.bin .mul .W64 (.load 1 0 4) (.lit 4)).eval (FE rF m0 m (R e) ret)).toNat = 4 * w := by
    show (BinOp.apply .mul .W64 ((FE rF m0 m (R e) ret).load 1 0 4) (BitVec.ofNat 64 4)).toNat = _
    rw [load_rest (r := 0) rfl, BitVec.add_zero, htag]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hword : wordOf m.dmem (jtA + BitVec.ofNat 64 (4 * w)) 4 = v.toNat :=
    (wordAt_of_digits (d := m.dmem) (a := jtA + BitVec.ofNat 64 (4 * w)) (n := 4)
      (v := v.toNat) (by simpa using v.isLt) fun i hi ↦
        (hbytes i (by simpa using hi)).trans (by
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
          apply UInt8.toNat.inj
          simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
          omega)).2
  have hload : (Sym.loadx 2 0 (.bin .mul .W64 (.load 1 0 4) (.lit 4)) 4).eval
      (FE rF m0 m (R e) ret) = BitVec.ofNat 64 v.toNat := by
    show (FE rF m0 m (R e) ret).load 2 (0 + _) 4 = _
    rw [hidx, load_rest (r := 1) rfl, Nat.zero_add]
    exact congrArg _ hword
  show Int64.ofBitVec (BinOp.apply .add .W64 ((FE rF m0 m (R e) ret).base 2 + BitVec.ofInt 64 0)
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec (jtA + BitVec.ofInt 64 0 + v.signExtend 64) = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hv]
  rfl

variable (hp : Placed code k) (hdk : DfKept) (V : Pre rF rt S σ (objs e) all m0)
include hp hdk V

/-- **`b1`, the return**, all the blocks given back. -/
theorem ret_at {st : MachineState} (T : Tail rF rt S σ all m0 m0 all st)
    (hcs : ∀ r ∈ csl, st.data.regs.get64 r = m0.regs.get64 r)
    (hpc : st.pc = Host.addrOf (k + b1Offset)) :
    Eventually (step1 Host.exe) (Done rF rt S σ all m0) st :=
  ret_done V (pushed V) hdk T (rest := []) (b1_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (q1_exit ▸ q1.run) (wfN V (T.kept V (pushed V)) 0) (m_n T.rsp 0) q1_facts.1 q1_facts.2.1
    (fun _ h ↦ by cases h) (fun r hr ↦ .inr ⟨hcs r (cs_mem hr), q1_facts.2.2 r (cs_mem hr)⟩) hpc

/-- **`b5`, the tail call of `free`** on the block `b`, the only one, its address the word `o` of
the `RHint` (`q` the run of `b5`). -/
theorem free_at {st stx : MachineState} {S0 SC : SState} {b : Blk} (hall : [b] = all)
    (T : Tail rF rt S σ all m0 m0 [] st) (hdx : stx.data.dmem = st.data.dmem)
    (hm : Match (FE rF m0 stx.data (R e) 0) S0 st.data)
    (hx : exec b5 S0 = some (SC, .jump "free")) (hmem : SC.mem = [])
    (hrsp : SC.reg .rsp = some (.ptr 0 ((rF.P + 8 + 0 : Nat) : Int)))
    {o : Nat} (ho : o + 8 ≤ 40) (hrdi : SC.reg .rdi = some (.load 1 o 8))
    (hcs : ∀ r ∈ csl, SC.reg r = some (.reg r) ∧ stx.data.regs.get64 r = m0.regs.get64 r)
    (hb : b.1 = BitVec.ofNat 64 (wordOf m0.dmem (e + BitVec.ofNat 64 o) 8))
    (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hpc : st.pc = Host.addrOf (k + b5Offset)) :
    Eventually (step1 Host.exe) (Done rF rt S σ all m0) st := by
  have hk : Kept m0.dmem stx.data.dmem := by rw [hdx]; exact T.kept V (pushed V)
  refine free_done_mem V (pushed V) hdk hSf hfree (d := []) hall T (stx := stx) hdx (rest := R e)
    (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) hx (wfR V hk 0) hm hmem hrsp (fun _ h ↦ by cases h)
    (fun r hr ↦ .inr ⟨(hcs r (cs_mem hr)).2, (hcs r (cs_mem hr)).1⟩) hrdi ?_ hpc
  show (FE rF m0 stx.data (R e) 0).load 1 o 8 = _
  rw [load_rest (r := 0) rfl, hb, hdx]
  exact congrArg _ (T.wordOf_obj V (pushed V) (o := (e, 40)) (by simp)
    (within_add (V.obj (e, 40) (by simp)).2.1 ho (by decide)))

end

omit [Host] in
/-- A `Vec`'s capacity word `o` bytes into the `RHint` is zero exactly when it frees nothing. -/
theorem vecFree_nil {d : DataMem} {o : Nat} :
    vecFree d (e + BitVec.ofNat 64 o) = [] ↔ wordOf d (e + BitVec.ofNat 64 o) 8 = 0 := by
  unfold vecFree
  rw [show fieldOf d (e + BitVec.ofNat 64 o) 0 = wordOf d (e + BitVec.ofNat 64 o) 8 by
    unfold fieldOf; rw [show 8 * 0 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]]
  split <;> simp_all

omit [Host] in
/-- Its buffer's address, when it has one: the next word. -/
theorem vecFree_cons {d : DataMem} {o : Nat} (h : wordOf d (e + BitVec.ofNat 64 o) 8 ≠ 0) :
    vecFree d (e + BitVec.ofNat 64 o) = [BitVec.ofNat 64 (wordOf d (e + BitVec.ofNat 64 (o + 8)) 8)] := by
  unfold vecFree ptrOf
  rw [word_off, word_off, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  simp [h]

/-- **`drop_glue::<RHint>` meets its contract** in `Run`'s form: the `RHint` at RDI and the jump
table its objects, its tag below 16, the blocks it frees (`rhintFree`) given back. -/
theorem rhint_run (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (σ : RtState) (e : BitVec 64) (all : List Blk) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre rF rt S σ (objs e) all m ∧ (reg m .rdi = e ∧ u32At m.dmem e 0 < 16 ∧
        RelJtAt m.dmem ".LJTI12_0" rhintDropJt ∧ all.map (·.1) = rhintFree m.dmem e))
      (Post rF rt S σ all) := by
  intro m0 ⟨V, hrdi, htag, hjt, hall⟩
  rw [hp.label entry_at, entry_eq]
  have P := pushed V
  have T0 : Tail rF rt S σ all m0 m0 [] ⟨m0, Host.addrOf (k + b0Offset)⟩ :=
    ⟨P.rsp, V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix⟩
  have htag' : wordOf m0.dmem e 4 < 16 := by
    have : u32At m0.dmem e 0 = wordOf m0.dmem e 4 := by
      unfold u32At; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    omega
  have hk0 : Kept m0.dmem m0.dmem := fun _ h ↦ h
  have hwf0 := wfR V hk0 0
  have hm0 : Match (FE rF m0 m0 (R e) 0) eS m0 := m_e P.rsp hrdi htag' (got_byte V T0) 0
  -- `b0` up to the jump, then the jump through the table.
  refine T0.write V P hdk ((((List.dropLast_prefix _).trans b0_in_code).trans hp.1 b0_ne))
    (q0_exit ▸ q0.run) (fun _ h ↦ by cases h) hwf0 hm0 rfl rfl (by rw [q0_mem]; simp)
    ⟨q0_regs.1, by decide⟩ rfl fun st1 T1 hm1 _ hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have hj1 : [⸨dir| jmp *%rax⸩].IsInfixAt Host.prog (k + (b0Offset + b0.dropLast.length)) := by
    rw [← b0_last]
    exact (Hints.infix_drop b0_in_code _).trans hp.1 (by rw [b0_last]; simp)
  rw [Nat.add_assoc] at hpc1
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine Eventually.bind (stepJmpVal_ok (p := []) hj1 hwf0.toWFRo hm1 q0_jmp) fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  have hw16 : wordOf m0.dmem e 4 < 16 := htag'
  rw [jt_target hw16 hjt rfl, jt_label hw16] at hpc2
  -- The state at the arm: as at the entry.
  have hdm2 : st2.data.dmem = m0.dmem := hm2.dmem_eq hwf0 q0_mem
  have hrsp2 : rspOf st2.data = rspOf m0 := reg_kept hm0 hm2 q0_regs.1 (by decide)
  have T2 : Tail rF rt S σ all m0 m0 [] st2 := T0.keep hrsp2 hdm2 (hm2.df.trans V.df)
  have hcs2 : ∀ r ∈ csl, st2.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦
    (hm2.regs r _ (q0_regs.2.2 r hr)).trans rfl
  have hrdi2 : reg st2.data .rdi = e := (reg_kept hm0 hm2 q0_regs.2.1 (by decide)).trans hrdi
  have hk2 : Kept m0.dmem st2.data.dmem := by rw [hdm2]; exact hk0
  have hwf2 := wfR V hk2 0
  have hm2' : Match (FE rF m0 st2.data (R e) 0) eS st2.data :=
    m_e (hrsp2.trans P.rsp) hrdi2 (by rw [hdm2]; exact htag') (got_byte V T2) 0
  have hw : ∀ {o : Nat}, (FE rF m0 st2.data (R e) 0).load 1 o 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (e + BitVec.ofNat 64 o) 8) := by
    intro o; rw [load_rest (r := 0) rfl, hdm2]
  have hfr := rhintFree_eq m0.dmem e
  have hu : u32At m0.dmem e 0 = wordOf m0.dmem e 4 := by
    unfold u32At; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [hu] at hfr
  rw [hfr] at hall
  -- The arm of `vecFree` at `o`: zero returns (through `kz`), else `free`.
  have hret : ∀ st, Tail rF rt S σ all m0 m0 [] st → all = [] →
      (∀ r ∈ csl, st.data.regs.get64 r = m0.regs.get64 r) → st.pc = Host.addrOf (k + b1Offset) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        Post rF rt S σ all m0 st'.data) st := fun st T h0 hcs hpc ↦ by
    subst h0
    exact (ret_at hp hdk V T hcs hpc).mono fun _ h ↦ h
  by_cases h15 : wordOf m0.dmem e 4 = 15
  · -- `Print`: its `String` at `8`.
    simp only [h15, ↓reduceIte, hp.label label_1_at, label_1_eq] at hpc2 hall
    refine T2.write V P hdk (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q4_exit ▸ q4.run)
      (fun _ h ↦ by cases h) hwf2 hm2' rfl rfl (by rw [q4_facts.1]; simp) ⟨q4_facts.2.1, by decide⟩ hpc2
      fun st3 T3 hm3 _ hpc3 ↦ ?_
    have hc : (cz 1 8).eval (FE rF m0 st2.data (R e) 0) = decide (wordOf m0.dmem (e + BitVec.ofNat 64 8) 8 = 0) := by
      show CmpOp.apply .eq .W64 ((FE rF m0 st2.data (R e) 0).load 1 8 8) (BitVec.ofNat 64 0) = _
      rw [hw, eq0, toNat_ofNat_word]
    have hcs3 : ∀ r ∈ csl, st3.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦
      (hm3.regs r _ (q4_facts.2.2 r hr)).trans (hcs2 r hr)
    simp only [PcOk, hc] at hpc3
    by_cases hz : wordOf m0.dmem (e + BitVec.ofNat 64 8) 8 = 0
    · simp only [hz, decide_true, ↓reduceIte, hp.label label_2_at, label_2_eq] at hpc3
      exact hret st3 T3 (List.map_eq_nil_iff.mp (hall.trans (vecFree_nil.mpr hz))) hcs3 hpc3
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] at hpc3
      rw [vecFree_cons hz] at hall
      obtain ⟨b, hb, h0⟩ := List.map_eq_singleton_iff.mp hall
      exact (free_at hp hdk V h0.symm T3 (stx := st2) (hm3.dmem_eq hwf2 q4_facts.1).symm hm3
        (q5b_exit ▸ q5b.run) q5b_facts.1 q5b_facts.2.1 (o := 16) (by decide) q5b_facts.2.2.1
        (fun r hr ↦ ⟨q5b_facts.2.2.2 r hr, hcs2 r hr⟩) hb hfree hSf hpc3).mono fun _ h ↦ h
  by_cases h467 : wordOf m0.dmem e 4 = 4 ∨ wordOf m0.dmem e 4 = 6 ∨ wordOf m0.dmem e 4 = 7
  · -- `AllocArm`, `WitnessStack`, `WitnessHeap`: the `Vec` at `16`.
    simp only [h15, h467, ↓reduceIte, hp.label label_3_at, label_3_eq] at hpc2 hall
    refine T2.write V P hdk (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q2_exit ▸ q2.run)
      (fun _ h ↦ by cases h) hwf2 hm2' rfl rfl (by rw [q2_facts.1]; simp) ⟨q2_facts.2.1, by decide⟩ hpc2
      fun st3 T3 hm3 _ hpc3 ↦ ?_
    have hc : (SBool.not (cz 1 16)).eval (FE rF m0 st2.data (R e) 0) =
        !decide (wordOf m0.dmem (e + BitVec.ofNat 64 16) 8 = 0) := by
      show (!CmpOp.apply .eq .W64 ((FE rF m0 st2.data (R e) 0).load 1 16 8) (BitVec.ofNat 64 0)) = _
      rw [hw, eq0, toNat_ofNat_word]
    have hcs3 : ∀ r ∈ csl, st3.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦
      (hm3.regs r _ (q2_facts.2.2 r hr)).trans (hcs2 r hr)
    simp only [PcOk, hc] at hpc3
    by_cases hz : wordOf m0.dmem (e + BitVec.ofNat 64 16) 8 = 0
    · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
        b2_next] at hpc3
      -- `b3`: on to the return.
      have hk3 : Kept m0.dmem st3.data.dmem := T3.kept V P
      refine T3.write V P hdk (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q3_exit ▸ q3.run)
        (fun _ h ↦ by cases h) (wfN V hk3 0) (m_n T3.rsp 0) rfl rfl (by rw [q3_facts.1]; simp)
        ⟨q3_facts.2.1, by decide⟩ hpc3 fun st4 T4 hm4 _ hpc4 ↦ ?_
      simp only [PcOk, hp.label label_2_at, label_2_eq] at hpc4
      exact hret st4 T4 (List.map_eq_nil_iff.mp (hall.trans (vecFree_nil.mpr hz)))
        (fun r hr ↦ (hm4.regs r _ (q3_facts.2.2 r hr)).trans (hcs3 r hr)) hpc4
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte, hp.label label_4_at, label_4_eq] at hpc3
      rw [vecFree_cons hz] at hall
      obtain ⟨b, hb, h0⟩ := List.map_eq_singleton_iff.mp hall
      exact (free_at hp hdk V h0.symm T3 (stx := st2) (hm3.dmem_eq hwf2 q2_facts.1).symm hm3
        (q5a_exit ▸ q5a.run) q5a_facts.1 q5a_facts.2.1 (o := 24) (by decide) q5a_facts.2.2.1
        (fun r hr ↦ ⟨q5a_facts.2.2.2 r hr, hcs2 r hr⟩) hb hfree hSf hpc3).mono fun _ h ↦ h
  · -- The other tags own no block.
    simp only [h15, h467, ↓reduceIte, hp.label label_2_at, label_2_eq] at hpc2 hall
    exact hret st2 T2 (List.map_eq_nil_iff.mp hall) hcs2 hpc2

end

end

/-! ## The contract -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

end

end ProverX64V3Clmul.Shim.Start.RHintDrop
