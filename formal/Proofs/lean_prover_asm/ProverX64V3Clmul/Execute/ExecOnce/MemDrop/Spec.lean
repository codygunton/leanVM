module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Tail
import ProverAsm.Heavy

/-!
# `drop_glue::<Mem>` meets `MemDropSpec` (x86-64)

The run in `Shim.Drop.Run`'s form (`mem_spec`): the pushes (`b0`), the pages (`b1` to `b3`,
`Cx.pages`), the page table's buffer (`b4`, `b5`, `Cx.pt`), the links' table (`Cx.links`), the
unwritten reads' buffer and the g-power table's first four (`b17` to `b26`, `Cx.vfree`), its last
by a tail call of `free` (`b27`, `b28`, `Cx.fin`). `memDrop_spec`: `MemDropSpec`, from `mem_spec`
with the callees' stack `S - 64`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list Cover
  Done ret_done free_done_mem)
open ProverX64V3Clmul.Execute.ExecuteMemMem
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes pageRegs)
open ProverX64V3Clmul.Hints (GPowHdr IndexHdr)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)

public section

theorem addr_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Every callee-saved register is pushed. -/
theorem mF_cover {m0 : MachineData} {st : MachineState} {Sx : SState} : Cover mF m0 st Sx :=
  Cover.of fun r hr ↦ .inl (by
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr <;>
      simp [mF, savedAt])

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

/-- **The g-power table's blocks**, as the drop frees them: the strides' and the two indices'
`Vec`s, the coarse index's tags last. -/
theorem gh_blocks {h : GPowHdr} {g : GPow} (hc : h.cap.toNat ≠ 0) {n n' : Nat}
    (hn : n = g.index.slots.size) (hn' : n' = g.coarse.slots.size) (h0 : n ≠ 0) (h0' : n' ≠ 0)
    (hl : n < 2 ^ 64) (hl' : n' < 2 ^ 64) :
    h.blocks g = (⟨h.cap, h.strides⟩ : VecHdr).block 8 ++
      (⟨BitVec.ofNat 64 n, h.index.slots⟩ : VecHdr).block 16 ++
      (⟨BitVec.ofNat 64 n, h.index.tags⟩ : VecHdr).block 1 ++
      (⟨BitVec.ofNat 64 n', h.coarse.slots⟩ : VecHdr).block 16 ++ [(h.coarse.tags, n')] := by
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  have e' : (BitVec.ofNat 64 n').toNat = n' := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl']
  rw [vblock_ne hc, vblock_ne (by rw [e]; exact h0), vblock_ne (by rw [e]; exact h0),
    vblock_ne (by rw [e']; exact h0'), e, e']
  simp [GPowHdr.blocks, IndexHdr.blocks, hn, hn']

section
variable (C : Cx k rt S Sf σ hm y m0 mp)
include C

/-- **The page table's buffer** (`b4`, `b5`): freed if its capacity is not `0`, to `b6`. -/
theorem Cx.pt {R : MachineState → Prop} (A : AtPt C st)
    (cont : ∀ st', Tail mF rt S σ (memFree hm y) m0 mp (preL hm y) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b6Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hcapW, -, -, hle, -⟩ := C.ptHdr
  refine A.T.test C.hdk (b4_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q4_exit ▸ q4.run) (C.wfT A.T 0)
    (C.mT A.T A.rbx 0) rfl q4_mem ⟨q4_rsp.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩ A.pc
    fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rbx, .r14], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
    reg_kept (C.mT A.T A.rbx 0) hm1 (q4_keep r hr) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide)
  have rbx1 : st1.data.regs.get64 .rbx = C.a := (kp .rbx (by simp)).trans A.rbx
  have hc : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval (TE m0 st.data C.a 0) =
      decide (hm.pt.cap.toNat = 0) := by
    show CmpOp.apply .eq .W64 ((TE m0 st.data C.a 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [C.tload A.T 0 (off := 0) (by decide) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcapW),
      BitVec.ofNat_toNat, BitVec.setWidth_eq, eq0]
  rw [hc] at hpc1
  by_cases h0 : hm.pt.cap.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, C.hp.label label_5_at, label_5_eq] at hpc1
    refine cont st1 ?_ rbx1 hpc1
    rw [preL, vblock_zero h0, List.append_nil]
    exact T1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b4_next] at hpc1
  have hp : pageRegs hm.pg y.pages ++ (hm.pt.ptr, 8 * hm.pt.cap.toNat) ::
      (hm.lv ++ (HashTable.block 32 hm.ctrl hm.t.mask ++ (hm.rd.block 4 ++ hm.gh.blocks y.g))) <+:
      memFree hm y := by
    rw [memFree_links, preL, vblock_ne h0]
    simp
  refine Shim.Drop.Tail.call C.V C.P C.hdk C.hSf C.hfree T1 (b5_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q5_exit ▸ q5.run) (C.wfT T1 _) rfl (C.mT T1 rbx1 _) rfl rfl q5_mem q5_regs.1 q5_keeps q5_regs.2
    ((kp .r14 (by simp)).trans A.r14) hpc1 hp fun st3 T3 hpc3 hsv3 _ ↦ ?_
  rw [Nat.add_assoc, b5_next] at hpc3
  refine cont st3 ?_ ((hsv3 .rbx rfl).trans rbx1) hpc3
  rw [preL, vblock_ne h0]
  exact T3

end


section
variable (C : Cx k rt S Sf σ hm y m0 mp)
include C

/-- The g-power table's index sizes: positive, below `2 ^ 64`. -/
theorem Cx.idx :
    y.g.index.slots.size ≠ 0 ∧ y.g.coarse.slots.size ≠ 0 ∧ y.g.index.slots.size < 2 ^ 64 ∧
      y.g.coarse.slots.size < 2 ^ 64 ∧ hm.gh.cap.toNat ≠ 0 := by
  have G := C.full.gpow
  have p1 := C.pos (hm.gh.index.slots, 16 * y.g.index.slots.size) (by
    simp [memFree, GPowHdr.blocks, Hints.IndexHdr.blocks])
  have p2 := C.pos (hm.gh.coarse.slots, 16 * y.g.coarse.slots.size) (by
    simp [memFree, GPowHdr.blocks, Hints.IndexHdr.blocks])
  have l1 := G.2.2.2.1.1.2.2.1.2
  have l2 := G.2.2.2.2.1.1.2.2.1.2
  have w1 := ProverAsm.Runtime.LibcWitness.wordOf_lt m0.dmem
    (C.a + 48#64 + BitVec.ofNat 64 Hints.indexOff + 16#64)
  have w2 := ProverAsm.Runtime.LibcWitness.wordOf_lt m0.dmem
    (C.a + 48#64 + BitVec.ofNat 64 Hints.coarseOff + 16#64)
  refine ⟨by simp at p1; omega, by simp at p2; omega, by rw [← l1]; exact w1, by rw [← l2]; exact w2,
    fun h ↦ G.2.1 (BitVec.eq_of_toNat_eq h)⟩

/-- **The g-power table's and the unwritten reads' blocks** in the drop's order. -/
theorem Cx.memFree_eq : memFree hm y = preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.tags⟩ : VecHdr).block 1 ++ (⟨BitVec.ofNat 64 y.g.coarse.slots.size, hm.gh.coarse.slots⟩ : VecHdr).block 16 ++
    [(hm.gh.coarse.tags, y.g.coarse.slots.size)] := by
  obtain ⟨h1, h2, l1, l2, hc⟩ := C.idx
  rw [memFree_links, gh_blocks hc rfl rfl h1 h2 l1 l2]
  simp only [preR, List.append_assoc]

/-- `b17`, `b18`: a `Vec`'s free, to `b19`. -/
theorem Cx.v0 {R : MachineState → Prop}
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preR hm y) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b17Offset))
    (cont : ∀ st', Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b19Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have G := C.full.gpow
  refine C.vfree (off := 24) (size := 4) (by decide) (b17_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q17_exit ▸ q17.run)
    qt_mem.1 qt_rsp.1 qt_rbx.1 (by rw [Nat.add_assoc, b17_next]) (b18_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q18_exit ▸ q18.run) qc_mem.1 qc_rsp.1 qc_keeps.1 qc_rdi.1
    (by rw [C.hp.label label_17_at, label_17_eq, Nat.add_assoc, b18_next]) C.full.reads
    (by rw [C.memFree_eq]; simp [List.append_assoc]) T rbx pc fun s T' r p ↦ cont s T' r (by rw [Nat.add_assoc, b18_next] at p; exact p)

/-- `b19`, `b20`: a `Vec`'s free, to `b21`. -/
theorem Cx.v1 {R : MachineState → Prop}
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b19Offset))
    (cont : ∀ st', Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b21Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have G := C.full.gpow
  refine C.vfree (off := 48) (size := 8) (by decide) (b19_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q19_exit ▸ q19.run)
    qt_mem.2.1 qt_rsp.2.1 qt_rbx.2.1 (by rw [Nat.add_assoc, b19_next]) (b20_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q20_exit ▸ q20.run) qc_mem.2.1 qc_rsp.2.1 qc_keeps.2.1 qc_rdi.2.1
    (by rw [C.hp.label label_19_at, label_19_eq, Nat.add_assoc, b20_next]) G.1
    (by rw [C.memFree_eq]; simp [List.append_assoc]) T rbx pc fun s T' r p ↦ cont s T' r (by rw [Nat.add_assoc, b20_next] at p; exact p)

/-- `b21`, `b22`: a `Vec`'s free, to `b23`. -/
theorem Cx.v2 {R : MachineState → Prop}
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b21Offset))
    (cont : ∀ st', Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b23Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have G := C.full.gpow
  refine C.vfree (off := 72) (size := 16) (by decide) (b21_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q21_exit ▸ q21.run)
    qt_mem.2.2.1 qt_rsp.2.2.1 qt_rbx.2.2.1 (by rw [Nat.add_assoc, b21_next])
    (b22_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q22_exit ▸ q22.run) qc_mem.2.2.1 qc_rsp.2.2.1 qc_keeps.2.2.1 qc_rdi.2.2.1
    (by rw [C.hp.label label_21_at, label_21_eq, Nat.add_assoc, b22_next]) (by have := G.2.2.2.1.1; rw [addr_add] at this; exact this)
    (by rw [C.memFree_eq]; simp [List.append_assoc]) T rbx pc fun s T' r p ↦ cont s T' r (by rw [Nat.add_assoc, b22_next] at p; exact p)

/-- `b23`, `b24`: a `Vec`'s free, to `b25`. -/
theorem Cx.v3 {R : MachineState → Prop}
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b23Offset))
    (cont : ∀ st', Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.tags⟩ : VecHdr).block 1) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b25Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have G := C.full.gpow
  refine C.vfree (off := 96) (size := 1) (by decide) (b23_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q23_exit ▸ q23.run)
    qt_mem.2.2.2.1 qt_rsp.2.2.2.1 qt_rbx.2.2.2.1 (by rw [Nat.add_assoc, b23_next])
    (b24_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q24_exit ▸ q24.run) qc_mem.2.2.2.1 qc_rsp.2.2.2.1 qc_keeps.2.2.2.1 qc_rdi.2.2.2.1
    (by rw [C.hp.label label_23_at, label_23_eq, Nat.add_assoc, b24_next])
    (by have := G.2.2.2.1.2.1; rw [addr_add, addr_add] at this; exact this)
    (by rw [C.memFree_eq]; simp [List.append_assoc]) T rbx pc fun s T' r p ↦ cont s T' r (by rw [Nat.add_assoc, b24_next] at p; exact p)

/-- `b25`, `b26`: a `Vec`'s free, to `b27`. -/
theorem Cx.v4 {R : MachineState → Prop}
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.tags⟩ : VecHdr).block 1) st) (rbx : st.data.regs.get64 .rbx = C.a)
    (pc : st.pc = Host.addrOf (k + b25Offset))
    (cont : ∀ st', Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++ (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16 ++ (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.tags⟩ : VecHdr).block 1 ++ (⟨BitVec.ofNat 64 y.g.coarse.slots.size, hm.gh.coarse.slots⟩ : VecHdr).block 16) st' →
      st'.data.regs.get64 .rbx = C.a → st'.pc = Host.addrOf (k + b27Offset) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have G := C.full.gpow
  refine C.vfree (off := 128) (size := 16) (by decide) (b25_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q25_exit ▸ q25.run)
    qt_mem.2.2.2.2.1 qt_rsp.2.2.2.2.1 qt_rbx.2.2.2.2.1 (by rw [Nat.add_assoc, b25_next])
    (b26_in_code.trans C.hp.1 (List.cons_ne_nil _ _))
    (q26_exit ▸ q26.run) qc_mem.2.2.2.2 qc_rsp.2.2.2.2 qc_keeps.2.2.2.2 qc_rdi.2.2.2.2
    (by rw [C.hp.label label_25_at, label_25_eq, Nat.add_assoc, b26_next]) (by have := G.2.2.2.2.1.1; rw [addr_add] at this; exact this)
    (by rw [C.memFree_eq]; simp [List.append_assoc]) T rbx pc fun s T' r p ↦ cont s T' r (by rw [Nat.add_assoc, b26_next] at p; exact p)

/-- **The end** (`b27`, `b28`): the coarse index's tags freed by a tail call of `free`. -/
theorem Cx.fin
    (T : Tail mF rt S σ (memFree hm y) m0 mp (preR hm y ++ hm.rd.block 4 ++
      (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++
      (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16 ++
      (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.tags⟩ : VecHdr).block 1 ++
      (⟨BitVec.ofNat 64 y.g.coarse.slots.size, hm.gh.coarse.slots⟩ : VecHdr).block 16) st)
    (rbx : st.data.regs.get64 .rbx = C.a) (pc : st.pc = Host.addrOf (k + b27Offset)) :
    Eventually (step1 Host.exe) (Done mF rt S σ (memFree hm y) m0) st := by
  obtain ⟨h1, h2, l1, l2, hc⟩ := C.idx
  have G := C.full.gpow
  have hv : VecHdrAt m0.dmem (C.a + BitVec.ofNat 64 152) ⟨BitVec.ofNat 64 y.g.coarse.slots.size, hm.gh.coarse.tags⟩
      y.g.coarse.slots.size := by
    have := G.2.2.2.2.1.2.1; rw [addr_add, addr_add] at this; exact this
  have hcap : (TE m0 st.data C.a 0).load 1 152 8 = BitVec.ofNat 64 y.g.coarse.slots.size := by
    rw [C.tload T 0 (by decide) hv.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc27 : (SBool.cmp .eq .W64 (.load 1 152 8) (.lit 0)).eval (TE m0 st.data C.a 0) = false := by
    show CmpOp.apply .eq .W64 ((TE m0 st.data C.a 0).load 1 152 8) (BitVec.ofNat 64 0) = false
    rw [hcap, eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l2]
    simpa using h2
  refine T.test C.hdk (b27_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q27_exit ▸ q27.run) (C.wfT T 0)
    (C.mT T rbx 0) rfl qt_mem.2.2.2.2.2 ⟨qt_rsp.2.2.2.2.2.trans tS_rsp.symm, by rw [tS_rsp]; rfl⟩ pc
    fun st1 T1 hm1 hd1 hpc1 ↦ ?_
  rw [hc27] at hpc1
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b27_next] at hpc1
  have rbx1 : st1.data.regs.get64 .rbx = C.a := by rw [hm1.regs _ _ qt_rbx.2.2.2.2.2]; exact BitVec.add_zero _
  have hall : (preR hm y ++ hm.rd.block 4 ++
      (⟨hm.gh.cap, hm.gh.strides⟩ : VecHdr).block 8 ++
      (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.slots⟩ : VecHdr).block 16 ++
      (⟨BitVec.ofNat 64 y.g.index.slots.size, hm.gh.index.tags⟩ : VecHdr).block 1 ++
      (⟨BitVec.ofNat 64 y.g.coarse.slots.size, hm.gh.coarse.slots⟩ : VecHdr).block 16) ++
      [(hm.gh.coarse.tags, y.g.coarse.slots.size)] = memFree hm y := by
    rw [memFree_links, gh_blocks hc rfl rfl h1 h2 l1 l2]
    simp only [preR, List.append_assoc]
  obtain ⟨hrsp, hrdi, hsv⟩ := q28_regs
  refine Shim.Drop.free_done C.V C.P C.hdk C.hSf C.hfree hall T1 (rest := [(C.a, memBytes), got])
    (b28_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (q28_exit ▸ q28.run) (C.wfT T1 0) (C.mT T1 rbx1 0) q28_mem
    hrsp hsv mF_cover hrdi ?_ hpc1
  show (TE m0 st1.data C.a 0).load 1 160 8 = hm.gh.coarse.tags
  rw [C.tload T1 0 (by decide) (v := hm.gh.coarse.tags.toNat) (by
    have := hv.2.1; rwa [addr_add] at this), BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-- **`drop_glue::<Mem>` in `Run`'s form**: from its entry, `Done`, given `free`'s contract with
`Sf ≤ S` bytes of stack. -/
theorem mem_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hm : MemHdrs) (y : Mem GPow) (σ : RtState) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre mF rt S σ [(reg m .rdi, memBytes)] (memFree hm y) m ∧ (∀ b ∈ memFree hm y, 0 < b.2) ∧
        MemDropAt m.dmem (reg m .rdi) hm y)
      (fun m m' ↦ Post mF rt S σ (memFree hm y) m m' ∧ HoleKept m m') := by
  intro m0 ⟨V, hpos, hfull⟩
  rw [hp.label entry_at, entry_eq]
  have hst : Shim.Drop.Left σ (memFree hm y) [] m0 (⟨m0, 0⟩ : MachineState).data.dmem := Shim.Drop.Left.of_kept fun _ h ↦ h
  have hmo : (reg m0 .rdi, memBytes) ∈ [(reg m0 .rdi, memBytes)] := List.mem_singleton_self _
  have aM := V.area_obj hst hmo within_self (show 0 < 768 by decide)
  have aG := V.area_got hst
  have hwf : (TE m0 m0 (reg m0 .rdi) 0).WF := by
    refine wf_of_list (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨V.frm_mapped hst, V.frm_noWrap⟩, aM.1, aG.1]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨aM.2, aG.2⟩, V.apart_og hmo within_self (show 0 < 768 by decide)⟩
  have hgb : ∀ j < 8, m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec j) :=
    fun j hj ↦ bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1 j hj
  have hm0 : Match (TE m0 m0 (reg m0 .rdi) 0) eS m0 := by
    have h0' : Match (TE m0 m0 (reg m0 .rdi) 0) (init [72, 768, 8] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] [] []
        [(.label "free@GOTPCREL", 2, 0)]) m0 :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(reg m0 .rdi, memBytes), got]) (mF.P + 8) 0).trans
          (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩
    exact h0'.withKnownBytes fun j hj ↦ by
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      exact hgb j hj
  refine df_then hdk (exec_at (R := fun st ↦ Match (TE m0 m0 (reg m0 .rdi) 0) q0.out st.data ∧
      PcOk (TE m0 m0 (reg m0 .rdi) 0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) q0.run hwf (fun _ h ↦ by rw [q0_exit] at h; cases h) rfl hm0
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 q0_find q0_written q0_regs.1
  have C : Cx k rt S Sf σ hm y m0 st1.data := ⟨V, P, hpos, hp, hdk, hfree, hSf, hfull⟩
  have T : Tail mF rt S σ (memFree hm y) m0 st1.data [] st1 :=
    ⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩
  obtain ⟨-, hptrW, hlenW, hle, -⟩ := C.ptHdr
  have rbx1 : st1.data.regs.get64 .rbx = C.a := by
    rw [hm1.regs _ _ q0_regs.2.1]; exact BitVec.add_zero _
  have r141 : st1.data.regs.get64 .r14 = hm.pt.ptr := by
    rw [hm1.regs _ _ q0_regs.2.2.1]
    show (TE m0 m0 (reg m0 .rdi) 0).load 1 8 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8) = _
    rw [hptrW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hplt : y.pages < 2 ^ 64 := by rw [← hlenW.2]; exact ProverAsm.Runtime.LibcWitness.wordOf_lt _ _
  have r151 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 y.pages := by
    rw [hm1.regs _ _ q0_regs.2.2.2]
    show (TE m0 m0 (reg m0 .rdi) 0).load 1 16 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8) = _
    rw [hlenW.2]
  have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval
      (TE m0 m0 (reg m0 .rdi) 0) = decide (y.pages = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((TE m0 m0 (reg m0 .rdi) 0).load 1 16 8)
      ((TE m0 m0 (reg m0 .rdi) 0).load 1 16 8)) (BitVec.ofNat 64 0) = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8))
      (BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8))) (BitVec.ofNat 64 0) = _
    rw [hlenW.2, and_self_eq0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hplt]
  -- From `b4` on.
  have rest : ∀ st', AtPt C st' → Eventually (step1 Host.exe) (Done mF rt S σ (memFree hm y) m0) st' :=
    fun st4 A ↦ C.pt A fun st6 T6 r6 p6 ↦ C.links T6 r6 p6 fun st17 T17 r17 p17 ↦
      C.v0 T17 r17 p17 fun s1 T1 r1 p1 ↦ C.v1 T1 r1 p1 fun s2 T2 r2 p2 ↦ C.v2 T2 r2 p2 fun s3 T3 r3 p3 ↦
        C.v3 T3 r3 p3 fun s4 T4 r4 p4 ↦ C.v4 T4 r4 p4 fun st27 T27 r27 p27 ↦ C.fin T27 r27 p27
  rw [q0_exit] at hpc1
  simp only [PcOk, hc0] at hpc1
  by_cases h0 : y.pages = 0
  · simp only [h0, decide_true, ↓reduceIte, hp.label label_3_at, label_3_eq] at hpc1
    exact rest st1 ⟨by rw [h0]; exact T, r141, rbx1, hpc1⟩
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  -- `b1`: R12 `0`, R13 `free`; on to the pages.
  have aG1 := V.area_got (T.kept P)
  have hwf1 : (ME m0 st1.data [got] 0).WF :=
    wf_of_list (fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact C.frmOk T
        · rw [List.mem_singleton] at hx; subst hx; exact aG1.1)
      (List.pairwise_pair.mpr aG1.2)
  have hM1 : Match (ME m0 st1.data [got] 0) b1S st1.data := by
    have h0' : Match (ME m0 st1.data [got] 0) (init [72, 8] [(.rsp, .ptr 0 8)] [] []
        [(.label "free@GOTPCREL", 1, 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨T.rsp.trans (eval_ptr8 _ _ _ _).symm, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩
    exact h0'.withKnownBytes fun j hj ↦ by
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      exact C.got_byte T hj
  obtain ⟨h1rsp, h112, h113, h1kp⟩ := q1_regs
  refine T.write V P hdk (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) (q1_exit ▸ q1.run) (fun _ h ↦ by cases h)
    hwf1 hM1 rfl rfl (by rw [q1_mem]; intro w hw; cases hw) ⟨h1rsp.trans b1S_rsp.symm, by rw [b1S_rsp]; rfl⟩ hpc1
    fun st2 T2 hm2 _ hpc2 ↦ ?_
  simp only [PcOk, Nat.add_assoc, b1_next] at hpc2
  have kp2 : ∀ r ∈ [Reg64.rbx, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r :=
    fun r hr ↦ kept_of hM1 hm2 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide) (h1kp r hr)
  refine C.pages _ 0 st2 rfl ⟨T2, by rw [hm2.regs _ _ h112]; rfl, by rw [hm2.regs _ _ h113]; rfl,
    (kp2 .r14 (by simp)).trans r141, (kp2 .r15 (by simp)).trans r151, (kp2 .rbx (by simp)).trans rbx1,
    by omega, hpc2⟩ rest

/-- **`drop_glue::<Mem>` meets `MemDropSpec`**, with `free`'s contract (`FreeSpec`, its stack `Sf`
at most the drop's callees' `S - 64`). -/
theorem memDrop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 64 ≤ S) :
    MemDropSpec rt S := by
  intro σ hm y bl m hpre
  have hS64 : 64 ≤ S := by omega
  obtain ⟨hpre', hpos⟩ := pre_of_memDropPre hS64 hpre
  have h := mem_spec (S := S - 64) hp hdk hfree (by omega) hm y σ m ⟨hpre', hpos, hpre.1⟩
  obtain ⟨-, rfl, -⟩ := hpre
  exact h.mono fun st ⟨h1, h2, hpost, hhole⟩ ↦ ⟨h1, h2, gluePost_of_post hS64 hpost, hhole⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.MemDrop.memDrop_spec
