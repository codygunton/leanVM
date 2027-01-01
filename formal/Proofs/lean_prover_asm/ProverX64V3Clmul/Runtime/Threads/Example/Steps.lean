import ProverX64V3Clmul.Runtime.Threads.Example.Lib

/-!
# Thread 0's stretch as `StepMine` steps (the example's sequential side)

Thread 0 runs `call malloc; movq $0, (%rax); call free`, holding no block at the start. Each step is proved as the
obligation of the stretch asks (`StepMine`): from EVERY view that agrees with its own memory on thread 0's bytes
(`Mine L H`), each library call from EVERY state of the library in `LibIn` (no byte of thread 0's or of the idle
pool's its own, in order, the held blocks live), the block that `malloc` returns joining `H` and the freed one leaving
it. A `malloc` that the contract lets fail or return a block the rest of the code cannot use (not thread 0's in
full, or on the call's stack, or RDI not the block) stops the sequential run there (`Q`'s second case).

- `stepMine_instr`, `stepMine_call`: an instruction, and a `call`, as a `StepMine` step;
- `stepMine_callM`, `stepMine_malloc`, `stepMine_store`, `stepMine_callF`, `stepMine_free`: the five steps;
- `runs0`: thread 0's stretch (`RunsMine`).
-/

namespace ProverAsm.Threads.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start
open ProverAsm.Threads.Site (retWith retWith_rax)
open ProverAsm.Threads.Lift (Keeps EndIn)

attribute [local instance] exHost

/-! ## Helpers -/

theorem of_inRange {M : BitVec 64 → Prop} {a q : BitVec 64} {n : Nat} (h : ∀ i < n, M (a + BitVec.ofNat 64 i))
    (hq : InRange a n q) : M q := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact e ▸ h _ hq

theorem mem_of_inRange {a q : BitVec 64} {n : Nat} (hq : InRange a n q) :
    q ∈ (List.range n).map fun i ↦ a + BitVec.ofNat 64 i :=
  List.mem_map.2 ⟨_, List.mem_range.2 hq, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem inRange_of {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) :=
  in_of_lt hi hn

/-- `operandAddr` of `(%r)`. -/
theorem operandAddr_reg (r : Reg64) (regs : Reg64s) (p : Std.Rco Int64) :
    operandAddr .W64 { base := some (.reg r), idx := none, disp := .int64 0 } regs p = regs.get64 r := by
  simp [operandAddr, AddrExpr.interp, ConstExpr.interp!, BitVec.toAddressSize, AddressSize.address_size,
    BitVec.take, BitVec.signed]

/-- The library's states in `LibIn` keep the rely on `Mine L H` after any byte they own changes. -/
theorem rely_closed {H : List (BitVec 64 × Nat)} {g' : G} {d₁ d₂ d₃ : DataMem} (hg : LibIn C blk L H g')
    (h₁₂ : Keeps (Mine L H) d₁ d₂) (h₂₃ : ∀ q, ¬ C.own g' q → d₃.get? q = d₂.get? q) : Keeps (Mine L H) d₁ d₃ :=
  fun q hq ↦ (h₂₃ q (hg.1 q hq)).trans (h₁₂ q hq)

theorem rsp_pushed (s : MachineData) (ret : Int64) : rspOf (pushed s ret) = rspOf s - 8#64 :=
  show (s.regs.set64 .rsp (rspOf s - 8#64)).get64 .rsp = _ from Sym.get64_set64_self _ _ _

theorem reg_pushed (s : MachineData) (ret : Int64) {r : Reg64} (h : r ≠ .rsp) : reg (pushed s ret) r = reg s r :=
  show (s.regs.set64 .rsp (rspOf s - 8#64)).get64 r = _ from Sym.get64_set64_ne _ _ (Ne.symm h)

theorem rsp_with (s : MachineData) (d : DataMem) : rspOf { s with dmem := d } = rspOf s := rfl

theorem reg_with (s : MachineData) (d : DataMem) (r : Reg64) : reg { s with dmem := d } r = reg s r := rfl

/-- Two of the example's addresses that are not equal. -/
theorem A_false {a b : Nat} (h : A a = A b) (hab : a ≠ b := by decide) (ha : a < 0x200000 := by decide)
    (hb : b < 0x200000 := by decide) : False :=
  A_ne (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) hab h

theorem budget_rt : rt.budget = 64 := rfl

/-- Thread 0's stack in the first memory: 256 bytes below `R0`. -/
def StackM (d : DataMem) : Prop := Mapped d 0x407f00#64 256

theorem stack_mine {H : List (BitVec 64 × Nat)} {i : Nat} (hi : i < 256) : Mine L H (0x407f00#64 + BitVec.ofNat 64 i) :=
  mine_stack (by have : (BitVec.ofNat 64 i).toNat = i := by simp; omega
                 bv_omega)

/-- The stack stays mapped in every view that agrees on thread 0's bytes. -/
theorem stackM_of {H : List (BitVec 64 × Nat)} {d d' : DataMem} (hs : StackM d) (hd : Keeps (Mine L H) d d') :
    StackM d' := fun i hi ↦ by rw [hd _ (stack_mine hi)]; exact hs i hi

/-- A range in thread 0's stack, in the 256 mapped bytes. -/
theorem in_stack {a q : BitVec 64} {n : Nat} (hq : InRange a n q) (hlo : 0x407f00 ≤ a.toNat)
    (hhi : a.toNat + n ≤ 0x408000) : InRange 0x407f00#64 256 q := by
  unfold InRange at *
  bv_omega

theorem stack_mine' {H : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRange 0x407f00#64 256 q) : Mine L H q :=
  of_inRange (fun _ hi ↦ stack_mine hi) h

theorem stackM_get {d : DataMem} {q : BitVec 64} (hs : StackM d) (h : InRange 0x407f00#64 256 q) :
    (d.get? q).isSome :=
  of_inRange (M := fun q ↦ (d.get? q).isSome) hs h

/-- The return slot, 8 below `R0`. -/
theorem slot_in {q : BitVec 64} (h : InRange (R0 - 8#64) 8 q) : InRange 0x407f00#64 256 q :=
  in_stack h (by decide) (by decide)

/-- The stack a library call uses: 64 bytes below the slot, and the slot. -/
theorem scratch_in {q : BitVec 64} (h : InRange (R0 - 8#64 - BitVec.ofNat 64 64) (64 + 8) q) :
    InRange 0x407f00#64 256 q :=
  in_stack h (by decide) (by decide)

theorem scratch_in' {q : BitVec 64} (h : InRange (R0 - 8#64 - BitVec.ofNat 64 64) 64 q) :
    InRange 0x407f00#64 256 q :=
  in_stack h (by decide) (by decide)

/-- The return address `retOf` reads at RSP `R0 - 8` from a view that agrees on thread 0's bytes. -/
theorem retOf_slot {H : List (BitVec 64 × Nat)} {m : MachineData} {d : DataMem} {x : Int64}
    (hr : rspOf m = R0 - 8#64) (hl : Mem.loadInt m.dmem (R0 - 8#64) 8 = some (x.toBitVec.toNat : Int))
    (hd : Keeps (Mine L H) m.dmem d) : retOf { m with dmem := d } = x := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  show Mem.loadInt d (rspOf m) 8 = _
  rw [hr, Sym.loadInt_congr (d := m.dmem) fun i hi ↦ hd _ (stack_mine' (slot_in (inRange_of hi (by decide)))), hl]

/-! ## Instructions as `StepMine` steps -/

/-- **An instruction as a `StepMine` step**: from every view that agrees on `Mine L H`, it ends in `P`, keeps the idle
bytes, writes none and has its entries. -/
theorem stepMine_instr {tb : BitVec 64} {H : List (BitVec 64 × Nat)} {s : MachineState}
    {P : MachineState → List (BitVec 64 × Nat) → Prop} (hl : ¬ exLib s.pc)
    (h : ∀ d, Keeps (Mine L H) s.data.dmem d → stepS Host.exe (view s d) fun st _ ws ↦
      P st H ∧ Keeps (IdleW L) d st.data.dmem ∧ (∀ sp ∈ ws, ∀ a ∈ addrs sp, ¬ IdleW L a) ∧
        ∃ cs, Changed (ntAt s.pc) d st.data.dmem ws cs) :
    StepMine exLib C Sp blk tb L H s P :=
  ⟨.inl ⟨hl, fun d hd ↦ stepS.mono (fun _ _ _ ⟨hP, hk, hw, hc⟩ ↦ ⟨⟨⟨_, hP, fun _ _ ↦ rfl, rfl⟩, hk, hw⟩, hc⟩)
    (h d hd)⟩, fun h ↦ absurd h hl⟩

/-- **`call l` as a `StepMine` step**: it writes only the return slot, a byte of thread 0's. -/
theorem stepMine_call {tb : BitVec 64} {H : List (BitVec 64 × Nat)} {s : MachineState}
    {P : MachineState → List (BitVec 64 × Nat) → Prop} {j : Nat} {l : String} (hj : Host.prog[j]? = some (callTo l))
    (hpc : s.pc = Host.addrOf j) (hl : ¬ exLib (Host.addrOf j)) (hnw : (rspOf s.data - 8#64).toNat + 8 ≤ 2 ^ 64)
    (hslot : ∀ i < 8, Mine L H (rspOf s.data - 8#64 + BitVec.ofNat 64 i))
    (hmap : Mapped s.data.dmem (rspOf s.data - 8#64) 8)
    (hP : ∀ d, Keeps (Mine L H) s.data.dmem d →
      P ⟨pushed { s.data with dmem := d } (Host.addrOf (j + 1)), Kraken.label! l⟩ H) :
    StepMine exLib C Sp blk tb L H s P := by
  refine stepMine_instr (hpc ▸ hl) fun d hd ↦ ?_
  have hmd : Mapped d (rspOf s.data - 8#64) 8 := fun i hi ↦ by rw [hd _ (hslot i hi)]; exact hmap i hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Sym.loadInt_isSome_of_get? d _ 8 hmd)
  have hs := call_stepS (s := { s.data with dmem := d }) hj hnw hv
  show stepS Host.exe ⟨{ s.data with dmem := d }, s.pc⟩ _
  rw [hpc]
  refine stepS.mono ?_ hs
  rintro st _ ws ⟨rfl, rfl⟩
  refine ⟨hP d hd, fun q hq ↦ get?_storeInt_out fun hin ↦ mine_not_idleW (of_inRange hslot hin) hq,
    fun sp hsp a ha ↦ ?_, [], ?_⟩
  · simp only [List.mem_singleton] at hsp
    subst hsp
    exact mine_not_idleW (of_inRange hslot ((Pool.mem_span8 hnw a).1 ha))
  · rw [ntAt_false]
    exact changed_store8 hnw _

/-! ## Thread 0's start -/

/-- Thread 0's registers and memory at the start: RSP `R0`, RDI `N` (the size it asks, and the address the witness
hands out). -/
noncomputable def m0 : MachineData := { regs := (({} : Reg64s).set64 .rsp R0).set64 .rdi mallocAt, dmem := mem0 }

/-- Thread 0 at `call malloc`. -/
noncomputable def s0 : MachineState := ⟨m0, Host.addrOf 36⟩

theorem rsp_m0 : rspOf m0 = R0 :=
  show ((({} : Reg64s).set64 .rsp R0).set64 .rdi mallocAt).get64 .rsp = R0 from
    (Sym.get64_set64_ne _ _ (by decide)).trans (Sym.get64_set64_self _ _ _)

theorem rsp_s0 : rspOf s0.data = R0 := rsp_m0

theorem rdi_m0 : reg m0 .rdi = mallocAt :=
  show ((({} : Reg64s).set64 .rsp R0).set64 .rdi mallocAt).get64 .rdi = mallocAt from Sym.get64_set64_self _ _ _

theorem stackM_mem0 : StackM mem0 := fun i hi ↦ by
  rw [get?_mem0]
  have h1 : (BitVec.ofNat 64 i).toNat = i := by simp; omega
  split_ifs <;> first | rfl | (exfalso; unfold rec1 at *; bv_omega)

/-! ## The five steps -/

/-- After `call malloc`. -/
def GoodM (s : MachineState) (H : List (BitVec 64 × Nat)) : Prop :=
  H = [] ∧ s.pc = Kraken.label! "malloc" ∧ rspOf s.data = R0 - 8#64 ∧ reg s.data .rdi = mallocAt ∧
    s.data.df = false ∧ StackM s.data.dmem ∧
    Mem.loadInt s.data.dmem (R0 - 8#64) 8 = some ((Host.addrOf 37).toBitVec.toNat : Int)

/-- Holding the block at `p` that `malloc` returned, at `pc`, RAX and RDI the block: all of it thread 0's, data
memory that does not wrap, off the stack a library call uses. -/
def Blk (pc : Int64) (s : MachineState) (H : List (BitVec 64 × Nat)) : Prop :=
  ∃ p, H = [(p, N)] ∧ s.pc = pc ∧ rspOf s.data = R0 ∧ reg s.data .rax = p ∧ reg s.data .rdi = p ∧
    s.data.df = false ∧ StackM s.data.dmem ∧ Mapped s.data.dmem p N ∧ NoWrap p N ∧
    (∀ i < N, Mine L H (p + BitVec.ofNat 64 i)) ∧ (∀ i < N, ¬ InRange (R0 - 8#64 - BitVec.ofNat 64 64) 72 (p + BitVec.ofNat 64 i))

/-- After `call free`. -/
def GoodF (s : MachineState) (H : List (BitVec 64 × Nat)) : Prop :=
  ∃ p, H = [(p, N)] ∧ s.pc = Kraken.label! "free" ∧ rspOf s.data = R0 - 8#64 ∧ reg s.data .rdi = p ∧
    s.data.df = false ∧ StackM s.data.dmem ∧ Mapped s.data.dmem p N ∧ NoWrap p N ∧
    (∀ i < N, Mine L H (p + BitVec.ofNat 64 i)) ∧ (∀ i < N, ¬ InRange (R0 - 8#64 - BitVec.ofNat 64 64) 72 (p + BitVec.ofNat 64 i)) ∧
    Mem.loadInt s.data.dmem (R0 - 8#64) 8 = some ((Host.addrOf 39).toBitVec.toNat : Int)

/-- Where thread 0's stretch ends: after `free`, or after a `malloc` whose block the code cannot use. -/
def Q0 (s : MachineState) (_ : List (BitVec 64 × Nat)) : Prop := s.pc = Host.addrOf 39 ∨ s.pc = Host.addrOf 37

theorem slot_mine {H : List (BitVec 64 × Nat)} : ∀ i < 8, Mine L H (R0 - 8#64 + BitVec.ofNat 64 i) :=
  fun _ hi ↦ stack_mine' (slot_in (inRange_of hi (by decide)))

theorem nolib36 : ¬ exLib (Host.addrOf 36) := by rw [a36, exLib_A (by decide)]; decide
theorem nolib37 : ¬ exLib (Host.addrOf 37) := by rw [a37, exLib_A (by decide)]; decide
theorem nolib38 : ¬ exLib (Host.addrOf 38) := by rw [a38, exLib_A (by decide)]; decide

/-- **`call malloc`.** -/
theorem stepMine_callM : StepMine exLib C Sp blk tb0 L [] s0 GoodM := by
  refine stepMine_call p36 rfl nolib36 (by rw [rsp_s0]; decide) (by rw [rsp_s0]; exact slot_mine)
    (fun i hi ↦ by rw [rsp_s0]; exact stackM_get stackM_mem0 (slot_in (inRange_of hi (by decide)))) fun d hd ↦ ?_
  have hsd : StackM d := stackM_of stackM_mem0 hd
  refine ⟨rfl, rfl, ?_, ?_, rfl, mapped_storeInt hsd, ?_⟩
  · rw [rsp_pushed, rsp_with, rsp_s0]
  · rw [reg_pushed _ _ (by decide), reg_with]; exact rdi_m0
  · unfold pushed
    rw [rsp_with, rsp_s0]
    exact TlsPair.loadInt_storeInt_self _ _ _

theorem heapW_malloc {g : G} {e : BitVec 64} {m : MachineData} {q : BitVec 64} {pc : Int64}
    (hpc : pc = Kraken.label! "malloc") (h : heapW glibcAlloc WLib.B g e pc m q) : InRange e 4 q := by
  have hm := hpc.trans l_malloc
  rcases h with ⟨hp | hp, -⟩ | ⟨hp, -⟩ | ⟨-, h⟩
  · exact (A_false (hm.symm.trans (hp.trans l_realloc))).elim
  · exact (A_false (hm.symm.trans (hp.trans l_free))).elim
  · exact (A_false (hm.symm.trans (hp.trans l_memalign))).elim
  · exact h

theorem heapW_free {g : G} {e : BitVec 64} {m : MachineData} {q : BitVec 64} {pc : Int64}
    (hpc : pc = Kraken.label! "free") (h : heapW glibcAlloc WLib.B g e pc m q) : oldBlk WLib.B g m q := by
  have hm := hpc.trans l_free
  rcases h with ⟨-, h⟩ | ⟨hp, -⟩ | ⟨hp | hp | hp | hp, -⟩
  · exact h
  · exact (A_false (hm.symm.trans (hp.trans l_memalign))).elim
  · exact (A_false (hm.symm.trans (hp.trans l_malloc))).elim
  · exact (A_false (hm.symm.trans (hp.trans l_calloc))).elim
  · exact (A_false (hm.symm.trans (hp.trans l_realloc))).elim
  · exact (A_false (hm.symm.trans (hp.trans l_memalign))).elim

/-- The stack a library call at RSP `R0 - 8` uses is thread 0's. -/
theorem scratch_mine {H : List (BitVec 64 × Nat)} {m : MachineData} {q : BitVec 64} (hr : rspOf m = R0 - 8#64)
    (h : scratch m rt.budget q) : Mine L H q := by
  unfold scratch at h
  rw [hr, budget_rt] at h
  exact stack_mine' (scratch_in' h)

theorem scratchRet_mine {H : List (BitVec 64 × Nat)} {m : MachineData} {q : BitVec 64} (hr : rspOf m = R0 - 8#64)
    (h : scratchRet m rt.budget q) : Mine L H q := by
  unfold scratchRet at h
  rw [hr, budget_rt] at h
  exact stack_mine' (scratch_in h)

/-- A library call's stack at RSP `R0 - 8`: data memory, as `StackOk` asks. -/
theorem stackOk_of {m : MachineData} (hr : rspOf m = R0 - 8#64) (hs : StackM m.dmem) : StackOk m rt.budget := by
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [hr, budget_rt]; decide
  · rw [hr]; decide
  · rw [hr]
    rw [budget_rt] at hi ⊢
    exact stackM_get hs (scratch_in (inRange_of hi (by decide)))

/-- The bytes a call's writes name at RSP `R0 - 8`, as a list. -/
def scratchList : List (BitVec 64) := (List.range 64).map fun i ↦ R0 - 8#64 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i

theorem mem_scratchList {m : MachineData} {q : BitVec 64} (hr : rspOf m = R0 - 8#64) (h : scratch m rt.budget q) :
    q ∈ scratchList := by
  unfold scratch at h
  rw [hr, budget_rt] at h
  exact mem_of_inRange h

/-- **`malloc`**, from every library state in `LibIn`: it returns to directive 37, writing only its stack and
thread 0's `errno` word, which are thread 0's. -/
theorem stepMine_malloc {s : MachineState} {H : List (BitVec 64 × Nat)} (hG : GoodM s H) :
    StepMine exLib C Sp blk tb0 L H s (fun s' _ ↦ s'.pc = Host.addrOf 37) := by
  obtain ⟨rfl, hpc, hrsp, hrdi, hdf, hst, hld⟩ := hG
  have hl : exLib s.pc := by rw [hpc, l_malloc, exLib_A (by decide)]; decide
  have hns : s.pc ≠ Kraken.label! "syscall" := fun e ↦ A_false ((l_malloc.symm.trans (hpc.symm.trans e)).trans l_syscall)
  have hheap : HeapPc glibcAlloc s.pc := hpc ▸ malloc_heap
  have hwr : ∀ (d : DataMem) q, scratch { s.data with dmem := d } rt.budget q ∨ InRange (tb0 + off) 4 q →
      Mine L [] q := fun d q h ↦ h.elim (scratch_mine hrsp) mine_errno
  have hcall : ∀ (g : G) (d : DataMem), LibIn C blk L [] g → Keeps (Mine L []) s.data.dmem d →
      ∀ Q : G → MachineState → Prop, (∀ g' st', st'.pc = Host.addrOf 37 →
        (∀ q, ¬ (scratch { s.data with dmem := d } rt.budget q ∨ InRange (tb0 + off) 4 q) → ¬ g.O q → ¬ g'.O q →
          st'.data.dmem.get? q = d.get? q) → Q g' st') → C.call tb0 g (view s d) Q := by
    intro g d hg hd Q hQ
    rw [call_heap (st := view s d) hheap]
    dsimp only [AllocCallIn]
    refine .inr (.inl ⟨hpc, trivial, stackOk_of hrsp (stackM_of hst hd), hdf, ?_, fun q hq ↦ ?_, ?_,
      fun g' st' hr ↦ hQ g' st' ?_ fun q hq h1 h2 ↦ hr.2.2.1 q ?_⟩)
    · show (rspOf s.data).toNat % 16 = 8
      rw [hrsp]; decide
    · rcases hq with hq | hq | hq
      · exact hg.1 q (scratchRet_mine hrsp hq)
      · exact hq.elim
      · exact hg.1 q (mine_errno hq)
    · show 0 < (reg s.data .rdi).toNat
      rw [hrdi]; decide
    · rw [hr.1]; exact retOf_slot hrsp hld hd
    · rintro (h | h | h)
      · exact hq h
      · exact h1 h
      · exact h2 h
  have hwr' : ∀ (g : G) (d : DataMem) q, C.wr tb0 g (view s d) q → Mine L [] q := fun g d q hq ↦ by
    rw [wr_heap (st := view s d) hheap] at hq
    exact hq.elim (fun h ↦ hwr d q (.inl h)) fun h ↦ hwr d q (.inr (heapW_malloc hpc h))
  refine ⟨.inr ⟨hl, hns, fun g d hg hd ↦ ⟨fun _ _ _ h ↦ h, fun q hq ↦ mine_not_idleW (hwr' g d q hq),
    fun q hq ↦ hg.1 q (hwr' g d q hq), ⟨g, retWith (view s d).data 0#64 (setErrno (tb0 + off) d), fun _ h ↦ h,
      fun Q hQ ↦ ?_⟩, ⟨scratchList ++ (List.range 4).map fun i ↦ tb0 + off + BitVec.ofNat 64 i, fun q hq ↦ ?_⟩,
    fun _ _ _ _ hg' h₁₂ h₂₃ ↦ rely_closed hg' h₁₂ h₂₃, fun Q hQ ↦ hcall g d hg hd Q fun g' st' hpc' hso ↦
      hQ g' st' (fun q hw ho ↦ absurd ho (hg.2.1 q hw)) ⟨st'.data, hpc', fun _ _ ↦ rfl, rfl⟩
        fun q ⟨hw, h1, h2⟩ ↦ hso q (fun h ↦ mine_not_idleW (hwr d q h) hw) h1 h2⟩⟩,
    fun _ g d hg hd Q hQ ↦ hcall g d hg hd Q fun g' st' hpc' hso ↦
      hQ g' st' (fun q hw ho ↦ absurd ho (hg.2.1 q hw)) (fun q ⟨hw, h1, h2⟩ ↦ hso q (fun h ↦ mine_not_idleW (hwr d q h) hw) h1 h2) hpc'⟩
  · rw [call_heap (st := view s d) hheap] at hQ
    dsimp only [AllocCallIn] at hQ
    rcases hQ with h | h | h | h | h
    · exact (A_false ((l_malloc.symm.trans (hpc.symm.trans h.1)).trans l_free)).elim
    · exact libCallAt_retM h (fun _ hq ↦ setErrno_out hq) (fun q ↦ setErrno_isSome _ q _)
        ⟨⟨fun _ _ hB _ ↦ hB, fun _ hk ↦ hk⟩, fun h0 ↦ absurd (retWith_rax _ _ _) h0⟩
    · exact (A_false ((l_malloc.symm.trans (hpc.symm.trans h.1)).trans l_calloc)).elim
    · exact (A_false ((l_malloc.symm.trans (hpc.symm.trans h.1)).trans l_realloc)).elim
    · exact (A_false ((l_malloc.symm.trans (hpc.symm.trans h.1)).trans l_memalign)).elim
  · rw [wr_heap (st := view s d) hheap] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ (mem_scratchList hrsp h)
    · exact List.mem_append_right _ (mem_of_inRange (heapW_malloc hpc h))

/-- **`movq $0, (%rax)`**: the store into the block, a byte of thread 0's. -/
theorem stepMine_store {s : MachineState} {H : List (BitVec 64 × Nat)} (hb : Blk (Host.addrOf 37) s H) :
    StepMine exLib C Sp blk tb0 L H s (Blk (Host.addrOf 38)) := by
  obtain ⟨p, rfl, hpc, hrsp, hrax, hrdi, hdf, hst, hmap, hnw, hmine, hscr⟩ := hb
  refine stepMine_instr (hpc ▸ nolib37) fun d hd ↦ ?_
  have hnw8 : p.toNat + 8 ≤ 2 ^ 64 := by unfold NoWrap N at hnw; omega
  have hmd : Mapped d p N := fun i hi ↦ by rw [hd _ (hmine i hi)]; exact hmap i hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    (Sym.loadInt_isSome_of_get? d p 8 fun i hi ↦ hmd i (by unfold N; omega))
  have ha : operandAddr .W64 { base := some (.reg .rax), idx := none, disp := .int64 0 } ({ s.data with dmem := d }).regs
      ⟨Host.addrOf 37, Host.addrOf (37 + 1)⟩ = p := (operandAddr_reg _ _ _).trans hrax
  have hs := Pool.store_stepS (s := { s.data with dmem := d }) p37 ha hnw8 hv
  show stepS Host.exe ⟨{ s.data with dmem := d }, s.pc⟩ _
  rw [hpc]
  refine stepS.mono ?_ hs
  rintro st _ ws ⟨hpc', hst', rfl⟩
  have hdm : st.data.dmem = Mem.storeInt d p 8 0 := by rw [hst']
  have hin : ∀ q, InRange p 8 q → Mine L [(p, N)] q := fun q hq ↦
    of_inRange (fun i hi ↦ hmine i (by unfold N; omega)) hq
  refine ⟨⟨p, rfl, hpc', ?_, ?_, ?_, ?_, ?_, ?_, hnw, hmine, hscr⟩, ?_, fun sp hsp a ha ↦ ?_, [], ?_⟩
  · rw [hst']; exact hrsp
  · rw [hst']; exact hrax
  · rw [hst']; exact hrdi
  · rw [hst']; exact hdf
  · rw [hdm]; exact mapped_storeInt (stackM_of hst hd)
  · rw [hdm]; exact mapped_storeInt hmd
  · rw [hdm]; exact fun q hq ↦ get?_storeInt_out fun h ↦ mine_not_idleW (hin q h) hq
  · simp only [List.mem_singleton] at hsp
    subst hsp
    exact mine_not_idleW (hin a ((Pool.mem_span8 hnw8 a).1 ha))
  · rw [hdm, ntAt_false]
    exact changed_store8 hnw8 0

/-- **`call free`.** -/
theorem stepMine_callF {s : MachineState} {H : List (BitVec 64 × Nat)} (hb : Blk (Host.addrOf 38) s H) :
    StepMine exLib C Sp blk tb0 L H s GoodF := by
  obtain ⟨p, rfl, hpc, hrsp, -, hrdi, hdf, hst, hmap, hnw, hmine, hscr⟩ := hb
  refine stepMine_call p38 hpc nolib38 (by rw [hrsp]; decide) (by rw [hrsp]; exact slot_mine)
    (fun i hi ↦ by rw [hrsp]; exact stackM_get hst (slot_in (inRange_of hi (by decide)))) fun d hd ↦ ?_
  have hmd : Mapped d p N := fun i hi ↦ by rw [hd _ (hmine i hi)]; exact hmap i hi
  refine ⟨p, rfl, rfl, ?_, ?_, hdf, mapped_storeInt (stackM_of hst hd), mapped_storeInt hmd, hnw, hmine, hscr, ?_⟩
  · rw [rsp_pushed, rsp_with, hrsp]
  · rw [reg_pushed _ _ (by decide), reg_with, hrdi]
  · unfold pushed
    rw [rsp_with, hrsp]
    exact TlsPair.loadInt_storeInt_self _ _ _

/-- **`free`**, from every library state in `LibIn`: the held block is live there, so the call is defined; it
returns to directive 39, writing only its stack and the block, which are thread 0's. -/
theorem stepMine_free {s : MachineState} {H : List (BitVec 64 × Nat)} (hF : GoodF s H) :
    StepMine exLib C Sp blk tb0 L H s (fun s' _ ↦ s'.pc = Host.addrOf 39) := by
  obtain ⟨p, rfl, hpc, hrsp, hrdi, hdf, hst, hmap, hnw, hmine, hscr, hld⟩ := hF
  have hl : exLib s.pc := by rw [hpc, l_free, exLib_A (by decide)]; decide
  have hns : s.pc ≠ Kraken.label! "syscall" := fun e ↦ A_false ((l_free.symm.trans (hpc.symm.trans e)).trans l_syscall)
  have hheap : HeapPc glibcAlloc s.pc := hpc ▸ free_heap
  have hN : N ≤ 2 ^ 64 := by unfold N; omega
  -- the block's bytes, as `oldBlk` names them in a state in which it is live
  have hblk : ∀ (g : G) (d : DataMem) q, LibIn C blk L [(p, N)] g →
      oldBlk WLib.B g { s.data with dmem := d } q → Mine L [(p, N)] q := by
    intro g d q hg ⟨n, hB, hq⟩
    have hn : n = N := g.uniq _ _ _ (by rw [reg_with, hrdi] at hB; exact hB) (hg.2.2.2 p N (List.mem_singleton_self _))
    subst hn
    rw [reg_with, hrdi] at hq
    exact of_inRange hmine hq
  have hwr : ∀ (g : G) (d : DataMem) q, LibIn C blk L [(p, N)] g →
      scratch { s.data with dmem := d } rt.budget q ∨ oldBlk WLib.B g { s.data with dmem := d } q →
        Mine L [(p, N)] q := fun g d q hg h ↦ h.elim (scratch_mine hrsp) (hblk g d q hg)
  have hcall : ∀ (g : G) (d : DataMem), LibIn C blk L [(p, N)] g → Keeps (Mine L [(p, N)]) s.data.dmem d →
      ∀ Q : G → MachineState → Prop, (∀ g' st', st'.pc = Host.addrOf 39 →
        (∀ q, ¬ (scratch { s.data with dmem := d } rt.budget q ∨ oldBlk WLib.B g { s.data with dmem := d } q) →
          ¬ g.O q → ¬ g'.O q → st'.data.dmem.get? q = d.get? q) → Q g' st') → C.call tb0 g (view s d) Q := by
    intro g d hg hd Q hQ
    have hmd : Mapped d p N := fun i hi ↦ by rw [hd _ (hmine i hi)]; exact hmap i hi
    have hr' : reg (view s d).data .rdi = p := hrdi
    have hrs' : rspOf (view s d).data = R0 - 8#64 := hrsp
    rw [call_heap (st := view s d) hheap]
    dsimp only [AllocCallIn]
    refine .inl ⟨hpc, trivial, stackOk_of hrsp (stackM_of hst hd), hdf, ?_, fun q hq ↦ ?_, ?_,
      fun g' st' hr ↦ hQ g' st' ?_ fun q hq h1 h2 ↦ hr.2.2.1 q ?_⟩
    · show (rspOf s.data).toNat % 16 = 8
      rw [hrsp]; decide
    · rcases hq with hq | hq | hq
      · exact hg.1 q (scratchRet_mine hrsp hq)
      · exact hg.1 q (hblk g d q hg hq)
      · exact hg.1 q (hblk g d q hg hq)
    · refine .inr ⟨N, ?_, ?_, ?_, fun i hi ↦ ⟨fun h ↦ ?_, hg.1 _ ?_⟩⟩
      · rw [hr']; exact hg.2.2.2 p N (List.mem_singleton_self _)
      · rw [hr']; exact hmd
      · rw [hr']; exact hnw
      · rw [hr'] at h
        unfold scratchRet at h
        rw [hrs', budget_rt] at h
        exact hscr i hi h
      · rw [hr']; exact hmine i hi
    · rw [hr.1]; exact retOf_slot hrsp hld hd
    · rintro (h | h | h)
      · exact hq h
      · exact h1 h
      · exact h2 h
  have hwr' : ∀ (g : G) (d : DataMem) q, LibIn C blk L [(p, N)] g → C.wr tb0 g (view s d) q →
      Mine L [(p, N)] q := fun g d q hg hq ↦ by
    rw [wr_heap (st := view s d) hheap] at hq
    exact hwr g d q hg (hq.imp_right (heapW_free hpc))
  refine ⟨.inr ⟨hl, hns, fun g d hg hd ↦ ⟨fun _ _ _ h ↦ h, fun q hq ↦ mine_not_idleW (hwr' g d q hg hq),
    fun q hq ↦ hg.1 q (hwr' g d q hg hq), ⟨retG glibcAlloc g (view s d), retA glibcAlloc (tb0 + off) g (view s d),
      fun q h ↦ ?_, fun Q hQ ↦ alloc_ret startApart ((call_heap (st := view s d) hheap Q).1 hQ)⟩,
    ⟨scratchList ++ (List.range N).map fun i ↦ p + BitVec.ofNat 64 i, fun q hq ↦ ?_⟩,
    fun _ _ _ _ hg' h₁₂ h₂₃ ↦ rely_closed hg' h₁₂ h₂₃, fun Q hQ ↦ hcall g d hg hd Q fun g' st' hpc' hso ↦
      hQ g' st' (fun q hw ho ↦ absurd ho (hg.2.1 q hw)) ⟨st'.data, hpc', fun _ _ ↦ rfl, rfl⟩
        fun q ⟨hw, h1, h2⟩ ↦ hso q (fun h ↦ mine_not_idleW (hwr g d q hg h) hw) h1 h2⟩⟩,
    fun _ g d hg hd Q hQ ↦ hcall g d hg hd Q fun g' st' hpc' hso ↦
      hQ g' st' (fun q hw ho ↦ absurd ho (hg.2.1 q hw))
        (fun q ⟨hw, h1, h2⟩ ↦ hso q (fun h ↦ mine_not_idleW (hwr g d q hg h) hw) h1 h2) hpc'⟩
  · have hg : retG glibcAlloc g (view s d) = g.free (reg s.data .rdi) := by
      simp only [retG, show (view s d).pc = Kraken.label! glibcAlloc.free from hpc, ite_true]; rfl
    rw [hg]
    exact .inl h
  · rw [wr_heap (st := view s d) hheap] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ (mem_scratchList hrsp h)
    · obtain ⟨n, hB, hq⟩ := heapW_free hpc h
      have hr' : reg (view s d).data .rdi = p := hrdi
      have hn : n = N := g.uniq _ _ _ (by rw [hr'] at hB; exact hB)
        (hg.2.2.2 p N (List.mem_singleton_self _))
      subst hn
      rw [hr'] at hq
      exact List.mem_append_right _ (mem_of_inRange hq)

/-- **Thread 0's stretch**, `call malloc; movq $0, (%rax); call free`, as `RunsMine`. -/
theorem runs0 : RunsMine exLib C Sp blk tb0 L Q0 s0 [] :=
  .step stepMine_callM fun _ _ hG ↦ .step (stepMine_malloc hG) fun s₂ H₂ hpc ↦ by
    by_cases hb : Blk (Host.addrOf 37) s₂ H₂
    · exact .step (stepMine_store hb) fun _ _ hb₃ ↦ .step (stepMine_callF hb₃) fun _ _ hF ↦
        .step (stepMine_free hF) fun _ _ h₅ ↦ .done (.inl h₅)
    · exact .done (.inr hpc)

end ProverAsm.Threads.Example
