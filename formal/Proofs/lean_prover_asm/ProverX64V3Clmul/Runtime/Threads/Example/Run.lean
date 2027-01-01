import ProverX64V3Clmul.Runtime.Threads.Example.Steps

/-!
# A concrete fair run of the real `arch` (the examples' first)

Two threads on the toy host (`Host.lean`) with the witness's library (`Lib.lean`). Every state is explicit:

| moment | move |
| --- | --- |
| 0 | thread 0: `call malloc` (the return address buffered) |
| 1 | thread 0: `malloc` (the witness hands out `mallocAt`, `N` bytes) |
| 2 | thread 0's buffer: the return address lands |
| 3 | thread 0: `movq $0, (%rax)` (buffered) |
| 4 | worker 1: `movq $0, (%rbx)`, a store to its record (buffered) |
| 5 | worker 1's buffer: the store lands |
| 6 | thread 0's buffer: the store into the block lands |
| 7 | thread 0: `call free` (the return address buffered) |
| 8 | thread 0: `free` |
| 9 | thread 0's buffer: the return address lands |
| 10… | no thread can move, every buffer empty: the state stays |

- `run`: the run; `run_fair`: it is fair; `no_step_stop`: a thread at a stop place has no step;
- the entries, memories and views along it (`e1`, `eB`, `eW`, `eF`; `MemOk`).
-/

namespace ProverAsm.Threads.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start
open ProverAsm.Threads.Site (retWith retWith_rax retWith_rsp)
open ProverAsm.Threads.Lift (Keeps)

attribute [local instance] exHost

/-- The example's machine. -/
noncomputable abbrev M := arch exLib C Sp

theorem ifp {c : Prop} {_ : Decidable c} {α : Sort _} {a b : α} (h : c) : (if c then a else b) = a := by simp [h]
theorem ifn {c : Prop} {_ : Decidable c} {α : Sort _} {a b : α} (h : ¬ c) : (if c then a else b) = b := by simp [h]

/-! ## Entries and memories -/

/-- The entry of a whole aligned 8-byte store at `a`, ending in `d'`. -/
def E (a : BitVec 64) (h : a.toNat + 8 ≤ 2 ^ 64) (d' : DataMem) : Ent :=
  ⟨(addrs (Pool.span8 a h)).map fun q ↦ (q, d'.get? q), false, false⟩

theorem es_eq {pc : Int64} {a : BitVec 64} (h : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0) (d' : DataMem) :
    (if sfAt pc then [fenceEnt] else []) ++ entriesOf (ntAt pc) [Pool.span8 a h] d' ++ [] = [E a h d'] := by
  rw [sfAt_false, ntAt_false, entries_span8 h hal]
  rfl

theorem E_bytes {a : BitVec 64} {h : a.toNat + 8 ≤ 2 ^ 64} {d' : DataMem} {x : BitVec 64 × Option UInt8}
    (hx : x ∈ (E a h d').bytes) : InRange a 8 x.1 ∧ x.2 = d'.get? x.1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact ⟨(Pool.mem_span8 h q).1 hq, rfl⟩

/-- A byte an entry names not keeps its value. -/
theorem get_apply_out {m : DataMem} {e : Ent} {q : BitVec 64} (h : ∀ x ∈ e.bytes, x.1 ≠ q) :
    (Ent.apply m e).get? q = m.get? q := by
  rw [apply_eq]
  exact Lift.get_foldl_put_nmem q e.bytes m fun hq ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact h x hx rfl

theorem isSome_foldl_put {q : BitVec 64} :
    ∀ (bs : List (BitVec 64 × Option UInt8)) (m : DataMem), (∀ x ∈ bs, x.2.isSome) → (m.get? q).isSome →
      ((bs.foldl put m).get? q).isSome
  | [], _, _, h => h
  | x :: bs, m, hb, h => by
    rw [List.foldl_cons]
    refine isSome_foldl_put bs _ (fun y hy ↦ hb y (List.mem_cons_of_mem _ hy)) ?_
    rw [get_put]
    split
    · exact hb x List.mem_cons_self
    · exact h

/-- **What the run's memories hold**: thread 0's stack, the block and worker 1's record are data memory, and the
pool's entry word is not. -/
def MemOk (d : DataMem) : Prop :=
  StackM d ∧ Mapped d mallocAt N ∧ Mapped d rec1 8 ∧ d.get? 0x700100#64 = none

theorem memOk_mem0 : MemOk mem0 := by
  refine ⟨stackM_mem0, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩ <;> rw [get?_mem0]
  · have h1 : (BitVec.ofNat 64 i).toNat = i := by unfold N at hi; simp; omega
    unfold N at hi
    split_ifs <;> first | rfl | (exfalso; rw [mallocAt_eq] at *; unfold N at *; bv_omega)
  · have h1 : (BitVec.ofNat 64 i).toNat = i := by simp; omega
    split_ifs <;> first | rfl | (exfalso; unfold rec1 at *; bv_omega)
  · unfold rec1; rw [mallocAt_eq]; unfold N; decide

/-- An entry on bytes away from the pool's entry word, with data values, keeps `MemOk`. -/
theorem memOk_apply {d : DataMem} {e : Ent} (hd : MemOk d) (hv : ∀ x ∈ e.bytes, x.2.isSome)
    (hp : ∀ x ∈ e.bytes, x.1 ≠ 0x700100#64) : MemOk (Ent.apply d e) := by
  have hs : ∀ q, (d.get? q).isSome → ((Ent.apply d e).get? q).isSome := fun q h ↦ by
    rw [apply_eq]; exact isSome_foldl_put _ _ hv h
  exact ⟨fun i hi ↦ hs _ (hd.1 i hi), fun i hi ↦ hs _ (hd.2.1 i hi), fun i hi ↦ hs _ (hd.2.2.1 i hi),
    (get_apply_out hp).trans hd.2.2.2⟩

theorem memOk_store {d : DataMem} {a : BitVec 64} {v : Int} (hd : MemOk d) (ha : ¬ InRange a 8 0x700100#64) :
    MemOk (Mem.storeInt d a 8 v) :=
  ⟨mapped_storeInt hd.1, mapped_storeInt hd.2.1, mapped_storeInt hd.2.2.1, (get?_storeInt_out ha).trans hd.2.2.2⟩

/-- The entry of a store, in a memory with the stored bytes data, has data values away from the pool's entry. -/
theorem E_ok {a : BitVec 64} {h : a.toNat + 8 ≤ 2 ^ 64} {d : DataMem} {v : Int} (hm : Mapped d a 8)
    (ha : ¬ InRange a 8 0x700100#64) :
    (∀ x ∈ (E a h (Mem.storeInt d a 8 v)).bytes, x.2.isSome) ∧
      ∀ x ∈ (E a h (Mem.storeInt d a 8 v)).bytes, x.1 ≠ 0x700100#64 := by
  refine ⟨fun x hx ↦ ?_, fun x hx e ↦ ha (e ▸ (E_bytes hx).1)⟩
  obtain ⟨hin, hv⟩ := E_bytes hx
  rw [hv]
  exact isSome_storeInt (of_inRange (M := fun q ↦ (d.get? q).isSome) hm hin)

/-! ## A thread at a stop place -/

/-- **A thread at a stop place has no step**: the library has no call there, and no instruction is there. -/
theorem no_step_stop {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} {n : Nat}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hn : n = 0x10001e ∨ n = 0x100023) (hp : t.st.pc = A n) :
    ¬ Step M i S S' := by
  have hb : n < 0x200000 := by omega
  have hl : exLib t.st.pc := by rw [hp, exLib_A hb]; rcases hn with rfl | rfl <;> decide
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e ↦ by
    rw [hp, l_syscall] at e
    exact A_false e (by omega) hb
  have hnm : ∀ tb g m g' x, ¬ Moves M tb g (t.st, m) g' x := fun tb g m g' x hm ↦ by
    obtain ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩ := hm
    · exact call_stop (st := view t.st m) hn hp h
    · exact h hl
  intro hs
  cases hs with
  | exec ht' _ _ _ _ _ hm _ => rw [ht] at ht'; cases ht'; exact hnm _ _ _ _ _ hm
  | execD ht' _ _ _ _ hd hm _ => rw [ht] at ht'; cases ht'; exact hnm _ _ _ _ _ hm
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw
  | wake _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs' => rw [ht] at ht'; cases ht'; exact hs'.1

theorem not_enabled_stop {S : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} {n : Nat}
    (ht : S.thr i = some t) (hr : t.mode = .run) (hn : n = 0x10001e ∨ n = 0x100023) (hp : t.st.pc = A n) :
    ¬ Enabled M i S := fun ⟨t', ht', _, _, hs⟩ ↦ by
  rw [ht] at ht'; cases ht'; exact no_step_stop ht hr hn hp hs

/-- The oldest group of one entry lands. -/
theorem pop_single {S : Sys MachineState DataMem Ent G} {i : Nat} {e : Ent} (h : S.buf i = [[e]]) :
    S.pop M i = ⟨Ent.apply S.mem e, S.thr, fun j ↦ if j = i then [] else S.buf j, S.lib⟩ := by
  unfold Sys.pop
  rw [h]
  rfl

/-! ## The states -/

/-- Thread 0 at the start. -/
noncomputable def t0 : Thr MachineState := ⟨s0, tb0, .run⟩

/-- Worker 1's registers and memory at its store: RBX its record. -/
noncomputable def wm0 : MachineData := { regs := ({} : Reg64s).set64 .rbx rec1, dmem := mem0 }

theorem rbx_wm0 : reg wm0 .rbx = rec1 :=
  show (({} : Reg64s).set64 .rbx rec1).get64 .rbx = rec1 from Sym.get64_set64_self _ _ _

/-- Worker 1 at its store. -/
noncomputable def tw : Thr MachineState := ⟨⟨wm0, Host.addrOf 41⟩, tb1, .run⟩

/-- The run's first state: thread 0 at `call malloc`, worker 1 at its store, the buffers empty, the library
owning the block. -/
noncomputable def S0 : Sys MachineState DataMem Ent G :=
  ⟨mem0, fun j ↦ if j = 0 then some t0 else if j = 1 then some tw else none, fun _ ↦ [], g0⟩

theorem view_empty (S : Sys MachineState DataMem Ent G) (i : Nat) (h : S.buf i = []) : S.view M i = S.mem := by
  simp [Sys.view, h, Arch.view]

/-! ### 0: `call malloc` -/

theorem hnw1 : (rspOf { m0 with dmem := mem0 } - 8#64).toNat + 8 ≤ 2 ^ 64 := by rw [rsp_with, rsp_m0]; decide

theorem hal1 : (rspOf { m0 with dmem := mem0 } - 8#64).toNat % 8 = 0 := by rw [rsp_with, rsp_m0]; decide

/-- Thread 0 at `malloc`'s entry. -/
noncomputable def l1 : MachineState := ⟨pushed { m0 with dmem := mem0 } (Host.addrOf 37), Kraken.label! "malloc"⟩

/-- `call malloc`'s entries. -/
noncomputable def es1 : List Ent :=
  (if sfAt s0.pc then [fenceEnt] else []) ++ entriesOf (ntAt s0.pc) [Pool.span8 _ hnw1] l1.data.dmem ++ []

noncomputable def e1 : Ent := E _ hnw1 l1.data.dmem

theorem es1_eq : es1 = [e1] := es_eq hnw1 hal1 _

noncomputable def S1 : Sys MachineState DataMem Ent G := S0.set 0 { t0 with st := l1 } S0.mem (S0.buf 0 ++ [es1]) S0.lib

theorem slot_in1 {q : BitVec 64} (h : InRange (rspOf { m0 with dmem := mem0 } - 8#64) 8 q) :
    InRange (R0 - 8#64) 8 q := by rw [rsp_with, rsp_m0] at h; exact h

theorem step0 : Step M 0 S0 S1 := by
  have hmap : Mapped mem0 (rspOf { m0 with dmem := mem0 } - 8#64) 8 := fun i hi ↦
    stackM_get stackM_mem0 (slot_in (slot_in1 (inRange_of hi (by decide))))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Sym.loadInt_isSome_of_get? _ _ 8 hmap)
  exact exec_nolib (t := t0) rfl rfl nolib36 (fun e ↦ A_false ((a36.symm.trans e).trans l_syscall)) (not_flushAt _)
    (moves_instr nolib36 (call_stepS (s := { m0 with dmem := mem0 }) p36 hnw1 hv)
      (by rw [ntAt_false]; exact changed_store8 hnw1 _))
    (by rw [show es1 = [e1] from es1_eq]; simp)

/-! ### 1: `malloc` -/

noncomputable def v1 : DataMem := S1.view M 0

theorem view_single (S : Sys MachineState DataMem Ent G) (i : Nat) {es : List Ent} (h : S.buf i = [es]) :
    S.view M i = es.foldl Ent.apply S.mem := by
  simp [Sys.view, Arch.view, h]
  rfl

theorem buf1 : S1.buf 0 = [es1] := rfl

theorem v1_eq : v1 = l1.data.dmem := by
  rw [v1, view_single S1 0 buf1]
  unfold es1
  rw [sfAt_false]
  simp only [Bool.false_eq_true, ite_false, List.nil_append]
  exact (changed_store8 hnw1 _).1

/-- The library after `malloc`. -/
noncomputable def g1 : G := retG glibcAlloc g0 (view l1 v1)

/-- Thread 0 after `malloc`. -/
noncomputable def l2 : MachineState := retA glibcAlloc (tb0 + off) g0 (view l1 v1)

noncomputable def S2 : Sys MachineState DataMem Ent G :=
  S1.set 0 { ({ t0 with st := l1 } : Thr MachineState) with st := l2 } S1.mem (S1.buf 0) g1

theorem rsp_l1 : rspOf l1.data = R0 - 8#64 := by rw [l1, rsp_pushed, rsp_with, rsp_m0]

theorem rdi_l1 : reg l1.data .rdi = mallocAt := by rw [l1, reg_pushed _ _ (by decide), reg_with, rdi_m0]

theorem pc_l1 : l1.pc = Kraken.label! "malloc" := rfl

theorem memOk_l1 : MemOk l1.data.dmem := by
  show MemOk (Mem.storeInt mem0 _ 8 _)
  refine memOk_store memOk_mem0 fun h ↦ ?_
  have := slot_in1 h
  unfold InRange R0 at this
  bv_omega

theorem memOk_v1 : MemOk v1 := v1_eq ▸ memOk_l1

theorem libIn0 : LibIn C blk L [] g0 := by
  refine ⟨fun q hq ho ↦ ?_, fun q hq ho ↦ ?_, trivial, fun _ _ h ↦ by cases h⟩
  · have hb : 0x10000 ≤ q.toNat ∧ q.toNat < 0x20000 := by
      change InRange mallocAt N q at ho
      unfold InRange at ho; rw [mallocAt_eq] at ho; unfold N at ho; bv_omega
    rcases hq.1 with h | h | h | h | ⟨_, h, _⟩
    · unfold InRange at h; simp only [L] at h; bv_omega
    · rw [tls0] at h; unfold InRange tb0 at h; bv_omega
    · rw [tls0] at h; simp only [L] at h; unfold InRange tb0 at h; bv_omega
    · have := image_lt h; omega
    · cases h
  · have hb : 0x10000 ≤ q.toNat ∧ q.toNat < 0x20000 := by
      change InRange mallocAt N q at ho
      unfold InRange at ho; rw [mallocAt_eq] at ho; unfold N at ho; bv_omega
    rcases hq with h | h
    · have := not_idle h
      unfold rec1 tb1 at this
      bv_omega
    · exact h

theorem mallocOk1 : MallocOk g0 (view l1 v1).data.dmem (reg (view l1 v1).data .rdi).toNat := by
  have hr : (reg (view l1 v1).data .rdi).toNat = N := by
    show (reg l1.data .rdi).toNat = N
    rw [rdi_l1]; rfl
  rw [hr]
  exact ⟨by decide, fun _ h ↦ h, by rw [mallocAt_eq]; unfold NoWrap N; decide, memOk_v1.2.1, fun i hi ↦ inRange_of hi (by decide)⟩

theorem l2_eq : l2 = retWith (view l1 v1).data mallocAt v1 := by
  unfold l2 retA
  rw [ifp (show (view l1 v1).pc = Kraken.label! glibcAlloc.malloc from rfl), ifp mallocOk1]
  rfl

theorem g1_eq : g1 = g0.alloc v1 N := by
  unfold g1 retG
  rw [ifn (show ¬ (view l1 v1).pc = Kraken.label! glibcAlloc.free from fun e ↦
      A_false ((l_malloc.symm.trans e).trans l_free)),
    ifp (show (view l1 v1).pc = Kraken.label! glibcAlloc.malloc from rfl)]
  show g0.alloc v1 (reg l1.data .rdi).toNat = _
  rw [rdi_l1]
  rfl

theorem g1_B : g1.B mallocAt N := by
  rw [g1_eq]
  refine .inr ⟨?_, rfl, rfl⟩
  have h := mallocOk1
  have hr : (reg (view l1 v1).data .rdi).toNat = N := by
    show (reg l1.data .rdi).toNat = N
    rw [rdi_l1]; rfl
  rw [hr] at h
  exact h

theorem g1_O (q : BitVec 64) : ¬ g1.O q := by
  rw [g1_eq]
  rintro ⟨h1, h2⟩
  have hok := mallocOk1
  have hr : (reg (view l1 v1).data .rdi).toNat = N := by
    show (reg l1.data .rdi).toNat = N
    rw [rdi_l1]; rfl
  rw [hr] at hok
  exact h2 ⟨hok, of_inRange (M := fun q ↦ ∃ i < N, q = mallocAt + BitVec.ofNat 64 i)
    (fun i hi ↦ ⟨i, hi, rfl⟩) h1⟩

/-- `malloc` as the witness's library takes it: defined, with its contract's premises. -/
theorem call_malloc1 : C.call tb0 g0 (view l1 v1) fun _ _ ↦ True := by
  rw [call_heap (st := view l1 v1) malloc_heap]
  dsimp only [AllocCallIn]
  refine .inr (.inl ⟨rfl, trivial, stackOk_of rsp_l1 memOk_v1.1, rfl, ?_, fun q hq ↦ ?_, ?_,
    fun _ _ _ ↦ trivial⟩)
  · show (rspOf l1.data).toNat % 16 = 8
    rw [rsp_l1]; decide
  · rcases hq with hq | hq | hq
    · exact libIn0.1 q (scratchRet_mine rsp_l1 hq)
    · exact hq.elim
    · exact libIn0.1 q (mine_errno hq)
  · show 0 < (reg l1.data .rdi).toNat
    rw [rdi_l1]; decide

theorem step1 : Step M 0 S1 S2 :=
  exec_lib (t := { t0 with st := l1 }) rfl rfl (fun e ↦ A_false ((l_malloc.symm.trans e).trans l_syscall))
    (not_flushAt _)
    (moves_lib (by rw [pc_l1, l_malloc, exLib_A (by decide)]; decide) call_malloc1
      (fun P hP ↦ alloc_ret startApart ((call_heap (st := view l1 v1) malloc_heap P).1 hP)) (by rw [l2_eq]; rfl))
    (fun j hj e he ↦ by simp [S1, S0, Sys.set, hj] at he)

/-! ### 2: the return address lands -/

noncomputable def S3 : Sys MachineState DataMem Ent G := S2.pop M 0

theorem buf2 : S2.buf 0 = [[e1]] := by
  show ([] ++ [es1]) = _
  rw [es1_eq]; rfl

theorem S3_eq : S3 = ⟨Ent.apply mem0 e1, S2.thr, fun j ↦ if j = 0 then [] else S2.buf j, g1⟩ := pop_single buf2

theorem mem3 : S3.mem = v1 := by
  rw [S3_eq, v1_eq]
  show Ent.apply mem0 e1 = l1.data.dmem
  exact apply_span8 (nt := false) hnw1 hal1 _

theorem buf3 (j : Nat) : S3.buf j = [] := by
  rw [S3_eq]
  by_cases h : j = 0
  · simp [h]
  · simp [h, S2, S1, S0, Sys.set]

/-! ### 3: `movq $0, (%rax)` -/

theorem pc_l2 : l2.pc = Host.addrOf 37 := by
  rw [l2_eq]
  show retOf (view l1 v1).data = _
  exact retOf_slot (H := []) rsp_l1 (by
    show Mem.loadInt (Mem.storeInt mem0 _ 8 _) _ 8 = _
    rw [rsp_with, rsp_m0]; exact TlsPair.loadInt_storeInt_self _ _ _) (fun _ _ ↦ by rw [v1_eq])

theorem rax_l2 : reg l2.data .rax = mallocAt := by rw [l2_eq]; exact retWith_rax _ _ _

theorem rsp_l2 : rspOf l2.data = R0 := by
  rw [l2_eq, retWith_rsp]
  show rspOf l1.data + 8#64 = R0
  rw [rsp_l1]; decide

theorem rdi_l2 : reg l2.data .rdi = mallocAt := by
  rw [l2_eq]
  show (((view l1 v1).data.regs.set64 .rax mallocAt).set64 .rsp _).get64 .rdi = _
  rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_ne _ _ (by decide)]
  exact rdi_l1

theorem df_l2 : l2.data.df = false := by rw [l2_eq]; rfl

theorem hnwB : mallocAt.toNat + 8 ≤ 2 ^ 64 := by rw [mallocAt_eq]; decide
theorem halB : mallocAt.toNat % 8 = 0 := by rw [mallocAt_eq]; decide

/-- Thread 0 after the store. -/
noncomputable def l3 : MachineState :=
  ⟨{ l2.data with dmem := Mem.storeInt (S3.view M 0) mallocAt 8 0 }, Host.addrOf 38⟩

noncomputable def esB : List Ent :=
  (if sfAt l2.pc then [fenceEnt] else []) ++ entriesOf (ntAt l2.pc) [Pool.span8 mallocAt hnwB] l3.data.dmem ++ []

noncomputable def eB : Ent := E mallocAt hnwB l3.data.dmem

theorem esB_eq : esB = [eB] := es_eq hnwB halB _

noncomputable def T2 : Thr MachineState := { ({ t0 with st := l1 } : Thr MachineState) with st := l2 }

noncomputable def S4 : Sys MachineState DataMem Ent G := S3.set 0 { T2 with st := l3 } S3.mem (S3.buf 0 ++ [esB]) S3.lib

theorem thr3_0 : S3.thr 0 = some T2 := by rw [S3_eq]; rfl

theorem view3 : S3.view M 0 = v1 := (view_empty S3 0 (buf3 0)).trans mem3

theorem step3 : Step M 0 S3 S4 := by
  have hmap : Mapped (S3.view M 0) mallocAt 8 := fun i hi ↦ by
    rw [view3]; exact memOk_v1.2.1 i (by unfold N; omega)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Sym.loadInt_isSome_of_get? _ _ 8 hmap)
  have ha : operandAddr .W64 { base := some (.reg .rax), idx := none, disp := .int64 0 }
      ({ l2.data with dmem := S3.view M 0 }).regs ⟨Host.addrOf 37, Host.addrOf (37 + 1)⟩ = mallocAt :=
    (operandAddr_reg _ _ _).trans rax_l2
  have hs : stepS Host.exe (view l2 (S3.view M 0)) fun st' _ ws ↦ st' = l3 ∧ ws = [Pool.span8 mallocAt hnwB] := by
    show stepS Host.exe ⟨_, l2.pc⟩ _
    rw [pc_l2]
    refine stepS.mono ?_ (Pool.store_stepS (s := { l2.data with dmem := S3.view M 0 }) p37 ha hnwB hv)
    rintro ⟨d, pc⟩ _ ws ⟨h1, h2, h3⟩
    exact ⟨by simp only at h1 h2; subst h1 h2; rfl, h3⟩
  have hl : ¬ exLib l2.pc := pc_l2 ▸ nolib37
  exact exec_nolib (t := T2) thr3_0 rfl hl (fun e ↦ A_false ((a37.symm.trans (pc_l2.symm.trans e)).trans l_syscall))
    (not_flushAt _) (moves_instr hl hs (by rw [ntAt_false]; exact changed_store8 hnwB _))
    (by rw [show esB = [eB] from esB_eq]; simp)

/-! ### 4: worker 1's store to its record -/

theorem buf4_1 : S4.buf 1 = [] := by simp [S4, Sys.set, buf3]

theorem mem4 : S4.mem = v1 := by rw [S4]; exact mem3

theorem hnwW : rec1.toNat + 8 ≤ 2 ^ 64 := by decide
theorem halW : rec1.toNat % 8 = 0 := by decide

/-- Worker 1 after its store. -/
noncomputable def lW : MachineState := ⟨{ wm0 with dmem := Mem.storeInt (S4.view M 1) rec1 8 0 }, Host.addrOf 42⟩

noncomputable def esW : List Ent :=
  (if sfAt (Host.addrOf 41) then [fenceEnt] else []) ++ entriesOf (ntAt (Host.addrOf 41)) [Pool.span8 rec1 hnwW]
    lW.data.dmem ++ []

noncomputable def eW : Ent := E rec1 hnwW lW.data.dmem

theorem esW_eq : esW = [eW] := es_eq hnwW halW _

noncomputable def S5 : Sys MachineState DataMem Ent G := S4.set 1 { tw with st := lW } S4.mem (S4.buf 1 ++ [esW]) S4.lib

theorem thr4_1 : S4.thr 1 = some tw := by simp [S4, S3_eq, S2, S1, S0, Sys.set]

theorem view4_1 : S4.view M 1 = v1 := (view_empty S4 1 buf4_1).trans mem4

theorem step4 : Step M 1 S4 S5 := by
  have hmap : Mapped (S4.view M 1) rec1 8 := fun i hi ↦ by rw [view4_1]; exact memOk_v1.2.2.1 i hi
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Sym.loadInt_isSome_of_get? _ _ 8 hmap)
  have ha : operandAddr .W64 { base := some (.reg .rbx), idx := none, disp := .int64 0 }
      ({ wm0 with dmem := S4.view M 1 }).regs ⟨Host.addrOf 41, Host.addrOf (41 + 1)⟩ = rec1 :=
    (operandAddr_reg _ _ _).trans rbx_wm0
  have hs : stepS Host.exe (view tw.st (S4.view M 1)) fun st' _ ws ↦ st' = lW ∧ ws = [Pool.span8 rec1 hnwW] := by
    refine stepS.mono ?_ (Pool.store_stepS (s := { wm0 with dmem := S4.view M 1 }) p41 ha hnwW hv)
    rintro ⟨d, pc⟩ _ ws ⟨h1, h2, h3⟩
    exact ⟨by simp only at h1 h2; subst h1 h2; rfl, h3⟩
  have hl : ¬ exLib (Host.addrOf 41) := by rw [a41, exLib_A (by decide)]; decide
  exact exec_nolib (t := tw) thr4_1 rfl hl (fun e ↦ A_false ((a41.symm.trans e).trans l_syscall))
    (not_flushAt _) (moves_instr hl hs (by rw [ntAt_false]; exact changed_store8 hnwW _))
    (by rw [show esW = [eW] from esW_eq]; simp)

/-! ### 5, 6: the two stores land -/

noncomputable def S6 : Sys MachineState DataMem Ent G := S5.pop M 1
noncomputable def S7 : Sys MachineState DataMem Ent G := S6.pop M 0

theorem buf5_1 : S5.buf 1 = [[eW]] := by
  simp [S5, Sys.set, buf4_1, esW_eq]

theorem buf5_0 : S5.buf 0 = [[eB]] := by
  simp [S5, S4, Sys.set, buf3, esB_eq]

theorem S6_eq : S6 = ⟨Ent.apply S5.mem eW, S5.thr, fun j ↦ if j = 1 then [] else S5.buf j, S5.lib⟩ :=
  pop_single buf5_1

theorem buf6_0 : S6.buf 0 = [[eB]] := by rw [S6_eq]; exact buf5_0

theorem S7_eq : S7 = ⟨Ent.apply S6.mem eB, S6.thr, fun j ↦ if j = 0 then [] else S6.buf j, S6.lib⟩ :=
  pop_single buf6_0

theorem buf7 (j : Nat) : S7.buf j = [] := by
  rw [S7_eq, S6_eq]
  by_cases h0 : j = 0
  · simp [h0]
  · by_cases h1 : j = 1
    · simp [h1]
    · simp [h0, h1, S5, S4, Sys.set, buf3]

/-! ### 7: `call free` -/

theorem memOk_l3 : MemOk l3.data.dmem := by
  show MemOk (Mem.storeInt (S3.view M 0) mallocAt 8 0)
  rw [view3]
  exact memOk_store memOk_v1 (by unfold InRange; rw [mallocAt_eq]; decide)

theorem memOk_lW : MemOk lW.data.dmem := by
  show MemOk (Mem.storeInt (S4.view M 1) rec1 8 0)
  rw [view4_1]
  exact memOk_store memOk_v1 (by unfold InRange rec1; decide)

theorem memOk6 : MemOk S6.mem := by
  rw [S6_eq]
  show MemOk (Ent.apply S4.mem eW)
  rw [mem4]
  have h := E_ok (h := hnwW) (v := 0) (d := S4.view M 1) (by rw [view4_1]; exact memOk_v1.2.2.1)
    (by unfold InRange rec1; decide)
  exact memOk_apply memOk_v1 h.1 h.2

theorem memOk7 : MemOk S7.mem := by
  rw [S7_eq]
  have h := E_ok (h := hnwB) (v := 0) (d := S3.view M 0) (by rw [view3]; exact fun i hi ↦ memOk_v1.2.1 i (by unfold N; omega))
    (by unfold InRange; rw [mallocAt_eq]; decide)
  exact memOk_apply memOk6 h.1 h.2

theorem view7 : S7.view M 0 = S7.mem := view_empty S7 0 (buf7 0)

noncomputable def T3 : Thr MachineState := { T2 with st := l3 }

theorem thr7_0 : S7.thr 0 = some T3 := by
  rw [S7_eq, S6_eq]
  show S5.thr 0 = _
  simp [S5, S4, Sys.set, T3]

theorem rsp_l3 : rspOf l3.data = R0 := rsp_l2
theorem rdi_l3 : reg l3.data .rdi = mallocAt := rdi_l2

theorem hnwF : (rspOf { l3.data with dmem := S7.view M 0 } - 8#64).toNat + 8 ≤ 2 ^ 64 := by
  rw [rsp_with, rsp_l3]; decide

theorem halF : (rspOf { l3.data with dmem := S7.view M 0 } - 8#64).toNat % 8 = 0 := by rw [rsp_with, rsp_l3]; decide

/-- Thread 0 at `free`'s entry. -/
noncomputable def l4 : MachineState := ⟨pushed { l3.data with dmem := S7.view M 0 } (Host.addrOf 39), Kraken.label! "free"⟩

noncomputable def esF : List Ent :=
  (if sfAt l3.pc then [fenceEnt] else []) ++ entriesOf (ntAt l3.pc) [Pool.span8 _ hnwF] l4.data.dmem ++ []

noncomputable def eF : Ent := E _ hnwF l4.data.dmem

theorem esF_eq : esF = [eF] := es_eq hnwF halF _

noncomputable def S8 : Sys MachineState DataMem Ent G := S7.set 0 { T3 with st := l4 } S7.mem (S7.buf 0 ++ [esF]) S7.lib

theorem slot_inF {q : BitVec 64} (h : InRange (rspOf { l3.data with dmem := S7.view M 0 } - 8#64) 8 q) :
    InRange (R0 - 8#64) 8 q := by rw [rsp_with, rsp_l3] at h; exact h

theorem step7 : Step M 0 S7 S8 := by
  have hmap : Mapped (S7.view M 0) (rspOf { l3.data with dmem := S7.view M 0 } - 8#64) 8 := fun i hi ↦ by
    rw [view7]; exact stackM_get memOk7.1 (slot_in (slot_inF (inRange_of hi (by decide))))
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Sym.loadInt_isSome_of_get? _ _ 8 hmap)
  exact exec_nolib (t := T3) thr7_0 rfl nolib38 (fun e ↦ A_false ((a38.symm.trans e).trans l_syscall))
    (not_flushAt _) (moves_instr nolib38 (call_stepS (s := { l3.data with dmem := S7.view M 0 }) p38 hnwF hv)
      (by rw [ntAt_false]; exact changed_store8 hnwF _))
    (by rw [show esF = [eF] from esF_eq]; simp)

/-! ### 8: `free` -/

noncomputable def v8 : DataMem := S8.view M 0

theorem v8_eq : v8 = l4.data.dmem := by
  show (S7.buf 0 ++ [esF]).flatten.foldl Ent.apply S7.mem = _
  rw [buf7, esF_eq, eF]
  have h := (changed_store8 (nt := false) (d := S7.mem) hnwF (Host.addrOf 39).toBitVec.toInt).1
  rw [List.append_nil, entries_span8 hnwF halF] at h
  simp only [List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_cons,
    List.foldl_nil]
  rw [← view7] at h ⊢
  exact h

theorem rsp_l4 : rspOf l4.data = R0 - 8#64 := by rw [l4, rsp_pushed, rsp_with, rsp_l3]

theorem rdi_l4 : reg l4.data .rdi = mallocAt := by rw [l4, reg_pushed _ _ (by decide), reg_with, rdi_l3]

theorem memOk_l4 : MemOk l4.data.dmem := by
  show MemOk (Mem.storeInt (S7.view M 0) _ 8 _)
  rw [view7]
  refine memOk_store memOk7 fun h ↦ ?_
  have := slot_inF h
  unfold InRange R0 at this
  bv_omega

theorem memOk_v8 : MemOk v8 := v8_eq ▸ memOk_l4

/-- The library after `free`. -/
noncomputable def g2 : G := retG glibcAlloc g1 (view l4 v8)

/-- Thread 0 after `free`. -/
noncomputable def l5 : MachineState := retA glibcAlloc (tb0 + off) g1 (view l4 v8)

noncomputable def S9 : Sys MachineState DataMem Ent G := S8.set 0 { ({ T3 with st := l4 } : Thr MachineState) with st := l5 } S8.mem (S8.buf 0) g2

theorem l5_eq : l5 = retWith (view l4 v8).data 0#64 v8 := by
  unfold l5 retA
  rw [ifn (show ¬ (view l4 v8).pc = Kraken.label! glibcAlloc.malloc from fun e ↦
    A_false ((l_free.symm.trans e).trans l_malloc))]
  unfold retSt
  rw [ifn (show ¬ ((view l4 v8).pc = Kraken.label! "pthread_key_create" ∨
      (view l4 v8).pc = Kraken.label! glibcAlloc.posixMemalign) from by
    rintro (e | e)
    · exact A_false ((l_free.symm.trans e).trans l_keycreate)
    · exact A_false ((l_free.symm.trans e).trans l_memalign))]
  rfl

theorem g2_eq : g2 = g1.free mallocAt := by
  unfold g2 retG
  rw [ifp (show (view l4 v8).pc = Kraken.label! glibcAlloc.free from rfl)]
  show g1.free (reg l4.data .rdi) = _
  rw [rdi_l4]

theorem libIn1 : LibIn C blk L [(mallocAt, N)] g1 :=
  ⟨fun q _ ↦ g1_O q, fun q _ ↦ g1_O q, trivial, fun p n h ↦ by
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact g1_B⟩

/-- `free` as the witness's library takes it: the block is live, so the call is defined. -/
theorem call_free8 : C.call tb0 g1 (view l4 v8) fun _ _ ↦ True := by
  rw [call_heap (st := view l4 v8) free_heap]
  dsimp only [AllocCallIn]
  have hr : reg (view l4 v8).data .rdi = mallocAt := rdi_l4
  have hrs : rspOf (view l4 v8).data = R0 - 8#64 := rsp_l4
  have hblk : ∀ q, oldBlk WLib.B g1 (view l4 v8).data q → InRange mallocAt N q := fun q ⟨n, hB, hq⟩ ↦ by
    rw [hr] at hB hq
    rw [g1.uniq _ _ _ hB g1_B] at hq
    exact hq
  refine .inl ⟨rfl, trivial, stackOk_of rsp_l4 memOk_v8.1, df_l2, ?_, fun q _ ↦ g1_O q, ?_, fun _ _ _ ↦ trivial⟩
  · rw [hrs]; decide
  · refine .inr ⟨N, ?_, ?_, ?_, fun i hi ↦ ⟨fun h ↦ ?_, g1_O _⟩⟩
    · rw [hr]; exact g1_B
    · rw [hr]; exact memOk_v8.2.1
    · rw [hr, mallocAt_eq]; unfold NoWrap N; decide
    · rw [hr] at h
      unfold scratchRet at h
      rw [hrs, budget_rt] at h
      have h1 : (BitVec.ofNat 64 i).toNat = i := by unfold N at hi; simp; omega
      unfold InRange R0 at h
      rw [mallocAt_eq] at h
      unfold N at hi h
      bv_omega

theorem thr8_0 : S8.thr 0 = some { T3 with st := l4 } := by simp [S8, Sys.set]

theorem buf8 (j : Nat) (hj : j ≠ 0) : S8.buf j = [] := by simp [S8, Sys.set, hj, buf7]

theorem lib8 : S8.lib = g1 := by
  show S7.lib = g1
  rw [S7_eq]
  show S6.lib = g1
  rw [S6_eq]
  show S3.lib = g1
  rw [S3_eq]

theorem step8 : Step M 0 S8 S9 :=
  exec_lib (t := { T3 with st := l4 }) thr8_0 rfl (fun e ↦ A_false ((l_free.symm.trans e).trans l_syscall))
    (not_flushAt _)
    (moves_lib (by show exLib (Kraken.label! "free"); rw [l_free, exLib_A (by decide)]; decide)
      (by rw [lib8]; exact call_free8)
      (fun P hP ↦ by rw [lib8] at hP; exact alloc_ret startApart ((call_heap (st := view l4 v8) free_heap P).1 hP))
      (by rw [l5_eq]; rfl))
    (fun j hj e he ↦ by rw [buf8 j hj] at he; simp at he)

/-! ### 9: the return address lands; then the state stays -/

noncomputable def S10 : Sys MachineState DataMem Ent G := S9.pop M 0

theorem buf9_0 : S9.buf 0 = [[eF]] := by
  simp [S9, S8, Sys.set, buf7, esF_eq]

theorem S10_eq : S10 = ⟨Ent.apply S9.mem eF, S9.thr, fun j ↦ if j = 0 then [] else S9.buf j, S9.lib⟩ :=
  pop_single buf9_0

theorem buf10 (j : Nat) : S10.buf j = [] := by
  rw [S10_eq]
  by_cases h : j = 0
  · simp [h]
  · simp only [h, ite_false]
    show (if j = 0 then _ else S8.buf j) = _
    rw [ifn h, buf8 j h]

theorem pc_l5 : l5.pc = A 0x10001e := by
  rw [l5_eq, ← a39]
  show retOf (view l4 v8).data = _
  exact retOf_slot (H := []) rsp_l4 (by
    show Mem.loadInt (Mem.storeInt _ _ 8 _) _ 8 = _
    rw [rsp_with, rsp_l3]; exact TlsPair.loadInt_storeInt_self _ _ _) (fun _ _ ↦ by rw [v8_eq])

theorem pc_lW : lW.pc = A 0x100023 := a42

theorem thr10 (j : Nat) : S10.thr j = if j = 0 then some { ({ T3 with st := l4 } : Thr MachineState) with st := l5 }
    else if j = 1 then some { tw with st := lW } else none := by
  rw [S10_eq]
  show S9.thr j = _
  by_cases h0 : j = 0
  · simp [h0, S9, Sys.set]
  · simp only [h0, ite_false]
    show (if j = 0 then _ else S8.thr j) = _
    rw [ifn h0]
    show (if j = 0 then _ else S7.thr j) = _
    rw [ifn h0, S7_eq, S6_eq]
    show S5.thr j = _
    by_cases h1 : j = 1
    · simp [h1, S5, Sys.set]
    · simp [h0, h1, S5, S4, S3_eq, S2, S1, S0, Sys.set]

theorem not_enabled10 (i : Nat) : ¬ Enabled M i S10 := by
  rintro ⟨t, ht, -, S', hs⟩
  rw [thr10] at ht
  by_cases h0 : i = 0
  · rw [ifp h0] at ht
    cases ht
    subst h0
    exact no_step_stop (by rw [thr10]; rfl) rfl (.inl rfl) pc_l5 hs
  · rw [ifn h0] at ht
    by_cases h1 : i = 1
    · rw [ifp h1] at ht
      cases ht
      subst h1
      exact no_step_stop (by rw [thr10]; rfl) rfl (.inr rfl) pc_lW hs
    · rw [ifn h1] at ht
      cases ht

/-! ## The run -/

/-- The run's states. -/
noncomputable def sts : Nat → Sys MachineState DataMem Ent G
  | 0 => S0 | 1 => S1 | 2 => S2 | 3 => S3 | 4 => S4 | 5 => S5 | 6 => S6 | 7 => S7 | 8 => S8 | 9 => S9
  | _ => S10

/-- Who moves: worker 1 at 4 and 5, thread 0 otherwise. -/
def who : Nat → Nat
  | 4 | 5 => 1
  | _ => 0

theorem sts_ge (n : Nat) : sts (n + 10) = S10 := rfl

theorem buf9_ne : S9.buf 0 ≠ [] := by rw [buf9_0]; simp

theorem buf2_ne : S2.buf 0 ≠ [] := by rw [buf2]; simp

/-- **The run.** -/
noncomputable def run : Run M where
  s := sts
  who := who
  next n := match n with
    | 0 => .inl step0
    | 1 => .inl step1
    | 2 => .inr (.inl (.head buf2_ne))
    | 3 => .inl step3
    | 4 => .inl step4
    | 5 => .inr (.inl (.head (show S5.buf 1 ≠ [] by rw [buf5_1]; simp)))
    | 6 => .inr (.inl (.head (show S6.buf 0 ≠ [] by rw [buf6_0]; simp)))
    | 7 => .inl step7
    | 8 => .inl step8
    | 9 => .inr (.inl (.head buf9_ne))
    | n + 10 => .inr (.inr ⟨not_enabled10, buf10, rfl⟩)

theorem run_s (n : Nat) : run.s n = sts n := rfl

/-- **The run is fair**: from the moment 10 on no thread can move and every buffer is empty; before, each buffer
that holds an entry flushes it at a later moment. -/
theorem run_fair : run.Fair := by
  refine ⟨fun i n ↦ ⟨n + 10, by omega, .inr (not_enabled10 i)⟩, fun i n hne ↦ ?_⟩
  match n, hne with
  | 0, h => exact absurd rfl h
  | 1, h =>
    have hi : i = 0 := by by_contra hi; exact h (by simp [run_s, sts, S1, S0, Sys.set, hi])
    subst hi; exact ⟨2, by omega, buf2_ne, rfl⟩
  | 2, h =>
    have hi : i = 0 := by by_contra hi; exact h (by simp [run_s, sts, S2, S1, S0, Sys.set, hi])
    subst hi; exact ⟨2, le_rfl, buf2_ne, rfl⟩
  | 3, h => exact absurd (buf3 i) h
  | 4, h =>
    have hi : i = 0 := by by_contra hi; exact h (by simp [run_s, sts, S4, Sys.set, hi, buf3])
    subst hi; exact ⟨6, by omega, by rw [run_s, sts, buf6_0]; simp, rfl⟩
  | 5, h =>
    by_cases hi : i = 1
    · subst hi; exact ⟨5, le_rfl, by rw [run_s, sts, buf5_1]; simp, rfl⟩
    · have hi0 : i = 0 := by
        by_contra hi0; exact h (by simp [run_s, sts, S5, S4, Sys.set, hi, hi0, buf3])
      subst hi0; exact ⟨6, by omega, by rw [run_s, sts, buf6_0]; simp, rfl⟩
  | 6, h =>
    have hi : i = 0 := by
      by_contra hi
      exact h (by rw [run_s, sts, S6_eq]; by_cases h1 : i = 1 <;> simp [h1, hi, S5, S4, Sys.set, buf3])
    subst hi; exact ⟨6, le_rfl, h, rfl⟩
  | 7, h => exact absurd (buf7 i) h
  | 8, h =>
    have hi : i = 0 := by by_contra hi; exact h (buf8 i hi)
    subst hi; exact ⟨9, by omega, buf9_ne, rfl⟩
  | 9, h =>
    have hi : i = 0 := by
      by_contra hi; exact h (by show S9.buf i = []; simp [S9, Sys.set, hi, buf8 i hi])
    subst hi; exact ⟨9, le_rfl, h, rfl⟩
  | n + 10, h => exact absurd (buf10 i) h

end ProverAsm.Threads.Example
