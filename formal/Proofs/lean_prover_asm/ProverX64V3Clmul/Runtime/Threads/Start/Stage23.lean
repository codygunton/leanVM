import ProverX64V3Clmul.Runtime.Threads.Start.HeadKit
import ProverX64V3Clmul.Runtime.Threads.Start.HeadSegs
import ProverX64V3Clmul.Runtime.Threads.Start.HeadAccess

/-!
# The start's twenty-fourth stage, first part: the loop head's stores and the record's address (threads, a
thread's start)

`hd_arr`: back from `__tls_get_addr` at the loop head's 12 (`StartAt.atHd12`'s facts), its frame the 128 bytes at
`sp - 376`: `WORKER_ID`'s store (12, `tls12_run`, the worker's number), `IN_TASK`'s (13, `tls13_run`, `1`), and the
walk that reads the pool's two words of the workers' array (`sArrW_run`: the number below the array's length, R13
the record 8 below its `Once` word, the frame's word at 56 three times the number), to `CURRENT`'s load (24).
`hd_cur` (24 → 31): `CURRENT` the handle's `Thread`, the count's `lock incq`, the handle stored at the frame's 24.
`hd_once` (31 → 250): the `Once` word INCOMPLETE `3`, the cold path to the call of `OnceLock::initialize`. Or the
start runs at `M`. Each piece carries the loop head's facts (`LhF.off`), the two thread-local words and the record's
`Once` word.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Kraken.Labels] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}
  {l : Label} {n : Nat}

/-- A thread-local word of the start is in the thread's block (`StartTlsIn`), by its label and size. -/
theorem tls_in (htls : StartTlsIn L i tb) (hw : (l, n) ∈ startTlsWords) :
    ∀ q, InRange (blockOf tb (addrOf l)) n q → InRange (L.tls i).1 (L.tls i).2 q :=
  htls (l, n) hw

/-- A thread-local word of the start is mapped and does not wrap (`StartTls`), by its label and size. -/
theorem tls_map {d : DataMem} (h : StartTls d tb) (hw : (l, n) ∈ startTlsWords) :
    Mapped d (blockOf tb (addrOf l)) n ∧ NoWrap (blockOf tb (addrOf l)) n :=
  h (l, n) hw

/-- A thread-local word of the start is off `DTORS` (`StartWordsApart.tls_dtors`), by its label and size. -/
theorem tls_dtors' (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (hw : (l, n) ∈ startTlsWords) :
    ∀ q, InRange (blockOf tb (addrOf l)) n q → ¬ InRange (addrOf dtorsKeyLabel) 8 q :=
  hwa.tls_dtors (l, n) hw

/-- **The record's words are apart from `DTORS`** (`StartWordsApart.blocks`, the second and the third blocks). -/
theorem rec_dtors (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, RecW wp num q → ¬ InRange (addrOf dtorsKeyLabel) 8 q := by
  have hb := hwa.blocks
  unfold startBlocks at hb
  have h1 := (List.pairwise_cons.1 (List.pairwise_cons.1 hb).2).1 _ List.mem_cons_self
  exact fun q hr ↦ hr.elim (fun h ↦ h1 _ List.mem_cons_self _ List.mem_cons_self q h)
    (fun h ↦ h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self q h)

/-- **The start's writes outside the record are off the record** (`StartWrO` against `RecW`): the thread's stack by
`hrs` (the record is a block of the heap, the stack `pthread`'s mapping), the thread-local words, `DTORS`, the
`errno` word and the count by `StartWordsApart.blocks`, the box by `StartWordsApart.reads`. So a walk that writes
within `StartWrO` keeps the record's 12 bytes. -/
theorem rec_off (hrs : ∀ q, RecW wp num q → ¬ InRange (L.stack i).1 (L.stack i).2 q)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, StartWrO L i tb box tp wp num q → ¬ RecW wp num q := by
  have hb := hwa.blocks
  unfold startBlocks at hb
  have he := (List.pairwise_cons.1 (List.pairwise_cons.1 hb).2).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hm : [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)] ∈
      startBlocks L i tb tp wp num := List.mem_cons_of_mem _ List.mem_cons_self
  intro q h hr
  rcases h with h | ⟨-, w, hw, h⟩ | h | h | h | h
  · exact hrs q hr h
  · exact rec_tls (l := w.1) (n := w.2) hwa hw q h hr
  · rcases hr with hr | hr
    · exact (hwa.reads _ hm _ List.mem_cons_self q hr).1 h
    · exact (hwa.reads _ hm _ (List.mem_cons_of_mem _ List.mem_cons_self) q hr).1 h
  · exact rec_tp hwa q hr (in_wide h (by decide))
  · exact rec_dtors hwa q hr h
  · rcases hr with hr | hr
    · exact he _ List.mem_cons_self _ List.mem_cons_self q hr h
    · exact he _ (List.mem_cons_of_mem _ List.mem_cons_self) _ List.mem_cons_self q hr h

omit [Kraken.Labels] in
/-- The record's `Once` word does not wrap (`StartRecord.noWrap`, its 12 bytes). -/
theorem once_noWrap (h : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12) :
    NoWrap (onceAddr wp num) 4 := by
  unfold NoWrap onceAddr workerBytes workerThread workerOnce at *
  bv_omega

omit [Kraken.Labels] in
/-- The record's address (R13 from the bounds check) is its handle word's. -/
theorem rec_addr : wp + BitVec.ofNat 64 num * 24#64 = wp + BitVec.ofNat 64 (workerBytes * num + workerThread) := by
  unfold workerBytes workerThread
  bv_omega

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **The loop head from 12 to `CURRENT`'s load (24)**: `WORKER_ID` and `IN_TASK` stored, the bounds check, R13 the
record, or the start runs at `M`. -/
theorem hd_arr (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (htls : StartTlsIn L i (L.tb i)) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kl : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hpn : NoWrap (p + BitVec.ofNat 64 poolWorkers) 16)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem) (hpc : s.pc = Host.addrOf (kl + 12))
    (hrsp : rspOf s.data = sp - 376#64) (hr14 : reg s.data .r14 = p)
    (hrbx : reg s.data .rbx = BitVec.ofNat 64 num) (hrax : reg s.data .rax = (L.tb i))
    (hdf : s.data.df = false) (honce : WordAt s.data.dmem (onceAddr wp num) 4 3) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 24 s' ∧ LhF rt sp (L.tb i) tp p wp num s'.data.dmem ∧
        WordAt s'.data.dmem (blockOf (L.tb i) (addrOf workerIdDtpoffLabel)) 8 num ∧
        WordAt s'.data.dmem (blockOf (L.tb i) (addrOf inTaskDtpoffLabel)) 1 1 ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 3 ∧ reg s'.data .rax = (L.tb i) ∧
        reg s'.data .r15 = (L.tb i) ∧ reg s'.data .r13 = wp + BitVec.ofNat 64 num * 24#64 ∧
        s'.data.df = false ∧ WordAt s'.data.dmem (sp - 376#64 + BitVec.ofNat 64 56) 8 (3 * num % 2 ^ 64) := by
  obtain ⟨nA, hlenA, hnA⟩ := f.len
  have hn64 : nA < 2 ^ 64 := hlenA.2 ▸ wordOf_lt8 _ _
  have hnum : num < 2 ^ 64 := by omega
  have hfl := stkFrame f.stack (o := 376) (len := 128) (by decide) (by decide)
  have hok : ∀ pc, HeadPc pc → StartPlace lib pc := fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he
  -- 12: `WORKER_ID`
  have hid : ∀ q, InRange (blockOf (L.tb i) (addrOf workerIdDtpoffLabel)) 8 q →
      InRange (L.tls i).1 (L.tls i).2 q := tls_in htls workerId_mem
  rcases wordO_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tb i) (addrOf workerIdDtpoffLabel)) (len := 8) (fun q hq ↦ .inr (.inl (hid q hq)))
      (fun q hq ↦ StartWrO.tls htls workerId_mem hq) (tls_dtors' hwa workerId_mem) (Ok₀ := HeadPc)
      hok (fun _ _ ↦ trivial)
      (tls12_run hkl hpc (by rw [hrax]; rfl) (tls_map f.tlsMap workerId_mem).1 (tls_map f.tlsMap workerId_mem).2)
      hp hmM hc
      (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hw1, hregs1, hdf1, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have f1 := f.off hstk htls hwa hap (X := InRange (blockOf (L.tb i) (addrOf workerIdDtpoffLabel)) 8)
    (fun q hq ↦ .inr (.inr (.inl (.inl hq)))) (fun q _ hx ↦ hso1 q hx)
    (fun q hq ↦ by
      obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
      rw [he]; exact hw1.1 _ hlt)
    (mp_tr f.cnt (by decide) fun q hq ↦ hso1 q fun hx ↦ tls_tp hwa workerId_mem q hx (in_wide hq (by decide)))
  have id1 : WordAt s1.data.dmem (blockOf (L.tb i) (addrOf workerIdDtpoffLabel)) 8 num := by
    have h := hw1
    rwa [hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnum] at h
  have once1 := wa_off hso1 (by decide) (fun q hq hx ↦ rec_tls hwa workerId_mem q hx (.inr hq)) honce
  -- 13: `IN_TASK`
  have hit : ∀ q, InRange (blockOf (L.tb i) (addrOf inTaskDtpoffLabel)) 1 q →
      InRange (L.tls i).1 (L.tls i).2 q := tls_in htls inTask_mem
  rcases wordO_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tb i) (addrOf inTaskDtpoffLabel)) (len := 1) (fun q hq ↦ .inr (.inl (hit q hq)))
      (fun q hq ↦ StartWrO.tls htls inTask_mem hq) (tls_dtors' hwa inTask_mem) (Ok₀ := HeadPc)
      hok (fun _ _ ↦ trivial)
      (tls13_run hkl hpc1 (by rw [hregs1, hrax]; rfl) (tls_map f1.tlsMap inTask_mem).1
        (tls_map f1.tlsMap inTask_mem).2)
      hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hpc2, hw2, hregs2, hdf2, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have f2 := f1.off hstk htls hwa hap (X := InRange (blockOf (L.tb i) (addrOf inTaskDtpoffLabel)) 1)
    (fun q hq ↦ .inr (.inr (.inl (.inr hq)))) (fun q _ hx ↦ hso2 q hx)
    (fun q hq ↦ by
      obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
      rw [he]; exact hw2.1 _ hlt)
    (mp_tr f1.cnt (by decide) fun q hq ↦ hso2 q fun hx ↦ tls_tp hwa inTask_mem q hx (in_wide hq (by decide)))
  have id2 := wa_off hso2 (by decide) (fun q hq hx ↦ id_inTask hwa q hq hx) id1
  have once2 := wa_off hso2 (by decide) (fun q hq hx ↦ rec_tls hwa inTask_mem q hx (.inr hq)) once1
  have hreg2 : ∀ g, reg s2.data g = reg s.data g := fun g ↦ (hregs2 g).trans (hregs1 g)
  -- 14 → 24: the bounds check and the record's address, reading the pool's two words
  have hfm2 := (stkFrame f2.stack (o := 376) (len := 128) (by decide) (by decide)).2.1
  have hat2 : HAt kl (sp - 376#64) p 14 s2 :=
    ⟨hpc2, (hreg2 .rsp).trans hrsp, (hreg2 .r14).trans hr14, hfm2⟩
  have hpw : p + 576#64 = p + BitVec.ofNat 64 poolWorkers := rfl
  have hg : Mapped s2.data.dmem (p + 576#64) 16 := fun j hj ↦ by
    rcases Nat.lt_or_ge j 8 with h | h
    · exact f2.workers.1 j h
    · obtain ⟨n', hw', -⟩ := f2.len
      have h' := hw'.1 (j - 8) (by omega)
      rwa [show p + BitVec.ofNat 64 poolWorkersLen + BitVec.ofNat 64 (j - 8) = p + 576#64 + BitVec.ofNat 64 j by
        simp only [poolWorkersLen]; bv_omega] at h'
  have hapw : Apart (sp - 376#64) 128 (p + 576#64) 16 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hap _ (ko_workers (LibcWitness.inRange_ofNat hj (by decide))).2 (hfl.1 _ hf)
  obtain ⟨n2, hlen2', hn2⟩ := f2.len
  have hlen2 : WordAt s2.data.dmem (p + 576#64 + 8#64) 8 n2 := by
    rw [show p + 576#64 + 8#64 = p + BitVec.ofNat 64 poolWorkersLen by simp only [poolWorkersLen]; bv_omega]
    exact hlen2'
  have hKf : ∀ q, InRange (sp - 376#64) 128 q → StartKept L i box tp dp p wp np nl num q :=
    fun q hq ↦ .inl (hstk q (hfl.1 q hq))
  rcases mix_upto hsys hsp hlib hy hG hcnt hown hFW
      (Rd := fun q ↦ InRange (sp - 376#64) 128 q ∨ InRange (p + 576#64) 16 q) (Wr := InRange (sp - 376#64) 128)
      (fun q hq ↦ by
        rcases hq with (h | h) | h
        · exact hKf q h
        · exact .inr (.inr (.inr (.inl (hpw ▸ h))))
        · exact hKf q h)
      (fun q hq ↦ .inl (hstk q (hfl.1 q hq))) (fun q hq hd ↦ hap q (off_dtors hd) (hfl.1 q hq))
      (fun q hq ht ↦ hap q (off_tp (in_wide ht (by decide))) (hfl.1 q hq)) (Ok₀ := HeadPc) hok
      (eventually_keepOk (sArrW_run hkl hfl.2.2 hat2 rfl hg (hpw ▸ hpn) hapw hlen2
        (by rw [hreg2, hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnum]; exact hn2)))
      hp2 hm2M hc2 (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨⟨hat3, hrax3, hrbx3, hr15_3, hr13_3, hdf3, hw56⟩, hso3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have f3 := f2.off hstk htls hwa hap (X := InRange (sp - 376#64) 128) (fun q hq ↦ .inl (hfl.1 q hq))
    (fun q _ hx ↦ hso3 q hx) (fun q hq ↦ by
      obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
      rw [he]; exact hat3.mapped _ hlt)
    (mp_tr f2.cnt (by decide) fun q hq ↦ hso3 q fun hx ↦ hap q (off_tp (in_wide hq (by decide))) (hfl.1 q hx))
  refine .inr ⟨m3, s3, by omega, hm3M, hp3, hc3, fun h ↦ hd3 (hd2 (hd1 h)), hat3, f3,
    wa_off hso3 (by decide) (fun q hq hx ↦ hap q (ko_tls (hid q hq)).2 (hfl.1 q hx)) id2,
    wa_off hso3 (by decide) (fun q hq hx ↦ hap q (ko_tls (hit q hq)).2 (hfl.1 q hx)) hw2,
    wa_off hso3 (by decide) (fun q hq hx ↦ hap q (ko_once hq).2 (hfl.1 q hx)) once2,
    hrax3.trans ((hreg2 .rax).trans hrax), hr15_3.trans ((hreg2 .rax).trans hrax), ?_,
    hdf3.trans (hdf2.trans (hdf1.trans hdf)), ?_⟩
  · rw [hr13_3, hreg2, hrbx, show wordOf s2.data.dmem (p + 576#64) 8 = wp.toNat from f2.workers.2,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [hreg2, hrbx] at hw56
    have h3 : (BitVec.ofNat 64 num * 3#64).toNat = 3 * num % 2 ^ 64 := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnum]
      simp only [BitVec.toNat_ofNat]
      omega
    rwa [h3] at hw56

/-- **The loop head from `CURRENT`'s load (24) to the `Once` word's load (31)**: `CURRENT` read (the handle's
`Thread`, set, so no `init_current`), the count's `lock incq` (the thread's second reference), RAX the handle, stored
at the frame's 24; or the start runs at `M`. -/
theorem hd_cur (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (htls : StartTlsIn L i (L.tb i)) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) (hox : o n ≤ x0) (hx0 : x0 + 3 < 2 ^ 63)
    {kl : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hanw : NoWrap tp 40) (hal : tp.toNat % 8 = 0)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (hat : HAt kl (sp - 376#64) p 24 s) (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem)
    (hrax : reg s.data .rax = (L.tb i))
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (1 + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (2 + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 31 s' ∧ LhF rt sp (L.tb i) tp p wp num s'.data.dmem ∧
        (∀ q, StartKept L i box tp dp p wp np nl num q → ¬ InRange (sp - 376#64 + BitVec.ofNat 64 24) 8 q →
          s'.data.dmem.get? q = s.data.dmem.get? q) ∧
        reg s'.data .rax = tp ∧ (∀ g, g ≠ .rax → reg s'.data g = reg s.data g) ∧ s'.data.df = s.data.df ∧
        WordAt s'.data.dmem (sp - 376#64 + BitVec.ofNat 64 24) 8 tp.toNat := by
  have hfl := stkFrame f.stack (o := 376) (len := 128) (by decide) (by decide)
  have hok : ∀ pc, HeadPc pc → StartPlace lib pc := fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he
  have hnw8 : NoWrap tp 8 := by unfold NoWrap at *; omega
  -- 24: `CURRENT`, the handle's `Thread`
  have hcu := tls_in htls current_mem
  rcases wordO_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tb i) (addrOf currentDtpoffLabel)) (len := 8) (fun q hq ↦ .inr (.inl (hcu q hq)))
      (fun q hq ↦ StartWrO.tls htls current_mem hq) (tls_dtors' hwa current_mem) (Ok₀ := HeadPc)
      hok (fun _ _ ↦ trivial)
      (tls24_run hkl hat.pc (by rw [hrax]; rfl) (tls_map f.tlsMap current_mem).1 (tls_map f.tlsMap current_mem).2)
      hp hmM hc (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hrax1, hregs1, hdf1, hmem1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have hrax1' : reg s1.data .rax = tp + 16#64 := by
    rw [hrax1, f.current.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- 25 → 27: `CURRENT` set
  have hat1 : HAt kl (sp - 376#64) p 25 s1 :=
    ⟨hpc1, (hregs1 .rsp (by decide)).trans hat.rsp, (hregs1 .r14 (by decide)).trans hat.r14,
      mp_tr hat.mapped (by decide) fun q _ ↦ hmem1 q⟩
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) hok
      (eventually_keepOk (sCur_run' hkl hfl.2.2 hat1 (by rw [hrax1']; unfold NoWrap at hanw; bv_omega)))
      hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hat2, hregs2, hdf2, hfk2⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have hmem2 : ∀ q, s2.data.dmem.get? q = s.data.dmem.get? q := fun q ↦ by
    by_cases hx : InRange (sp - 376#64) 128 q
    · exact (hfk2 q (by rw [BitVec.add_zero]; exact hx)).trans (hmem1 q)
    · exact (hso2 q hx).trans (hmem1 q)
  -- 27: the count's `lock incq`
  have hl27 : ¬ lib s2.pc := by rw [hat2.pc]; exact not_lib_at hlib hkl code27
  have hb27 : reg s2.data .rax = tp + BitVec.ofInt 64 16 := by
    rw [hregs2 .rax (by decide), hrax1']; rfl
  have hf2 : Mapped s2.data.dmem tp 8 := fun j hj ↦ by rw [hmem2]; exact f.cnt j hj
  have hst27 := rmw_stepA (lib := lib) (Call := Call) (Spawn := Spawn) (F := F) (Wa := fun _ ↦ False)
    (tb := (L.tb i)) hkl incStep27.1 hy (fun q hF hq ↦ hFW q (.inr (.inr (.inr (.inl hq)))) hF) hat2.pc hl27
    hb27 hnw8 (fun d hd j hj ↦ hy.mapped _ _ hd _ (.inr (LibcWitness.inRange_ofNat hj (by decide))) (hf2 j hj))
    (fun d hd ↦ by
      obtain ⟨sd, spc⟩ := s2
      have hpc2 := hat2.pc
      simp only at hpc2 hb27
      subst hpc2
      exact one_inc27 hkl (m := { sd with dmem := d }) hb27 (by unfold NoWrap at hnw8; omega) hal hd)
  have hsp27 : StepP lib Call Spawn (L.tb i) F (fun _ ↦ False) (StartRd L i box tp dp p wp np nl num) R Lg
      (StartPlace lib) (fun _ ↦ True) s2 _ :=
    ⟨⟨hst27.1, Lift.AtomAt.mono (fun _ h ↦ h) (fun q h ↦ .inr (.inr (.inr (.inr (.inl h))))) hst27.2⟩,
      hok _ ⟨kl, 27, hkl, .inl (by decide), hat2.pc⟩, trivial⟩
  rcases rmw_upto hsys hsp r i n hlib hy hG hkl code27 incStep27.1 hsp27 hat2.pc hb27 hnw8
      (fun d hd j hj ↦ hy.mapped _ _ hd _ (.inr (LibcWitness.inRange_ofNat hj (by decide))) (hf2 j hj)) hp2 hm2M
      Lift.noReadOn_none hcnt hown hc2 (fun q hq hd ↦ (dtors_apart hwa).2.2 _ hd (in_wide hq (by decide))) with
    hrun | ⟨m3', s3, hm3, hm3M, ⟨⟨hpc3, hregs3, hdf3, hmap3⟩, hkept3⟩, hp3, hoeq, d, hxd, hw3, hfl3, -, -, hd3, -⟩
  · exact .inl hrun
  have hole : o m3' ≤ x0 := by
    have hnm : n ≤ m := hp.1.1.1
    have h := countOn_le hcnt (m3' - n) (by omega)
      (by rw [show n + (m3' - n) = m3' by omega]; exact hp3.1.1.2.1.mono (by omega))
    rw [show n + (m3' - n) = m3' by omega] at h
    omega
  obtain ⟨hv3, hsf3, hzf3⟩ := cnt_inc hxd (by omega) incStep27.2.1 incStep27.2.2.1 incStep27.2.2.2 hfl3
  have hc3 : WordAt ((r.s (m3' + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3' + 1)) := by
    rw [hv3] at hw3; rw [hoeq, show 2 + o m3' = 1 + o m3' + 1 by omega]; exact hw3
  have f3 := f.off hstk htls hwa hap (X := InRange tp 8) (d := s.data.dmem) (d' := s3.data.dmem)
    (fun q hq ↦ .inr (.inr (.inr hq))) (fun q hk hx ↦ (hkept3 q hk hx).trans (hmem2 q))
    (fun q hq ↦ by
      obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
      rw [he]; exact hmap3 _ hlt) hmap3
  have hat3 : HAt kl (sp - 376#64) p 28 s3 :=
    ⟨hpc3.trans (congrArg Host.addrOf (by omega)), (hregs3 .rsp).trans hat2.rsp, (hregs3 .r14).trans hat2.r14,
      (stkFrame f3.stack (o := 376) (len := 128) (by decide) (by decide)).2.1⟩
  -- 28 → 31: no overflow, RAX the handle, stored at 24
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) hok
      (eventually_keepOk (sInc_run' hkl hfl.2.2 hat3 hsf3 hzf3)) hp3 hm3M hc3 (hKi := KeptIn.a) with
    hrun | ⟨m4, s4, hm4, hm4M, ⟨⟨hat4, hrax4, hregs4, hdf4, hw24, hk32, hk0⟩, hso4⟩, hp4, hc4, hd4⟩
  · exact .inl hrun
  have f4 := f3.off hstk htls hwa hap (X := InRange (sp - 376#64) 128) (fun q hq ↦ .inl (hfl.1 q hq))
    (fun q _ hx ↦ hso4 q hx) (fun q hq ↦ by
      obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
      rw [he]; exact hat4.mapped _ hlt)
    (mp_tr f3.cnt (by decide) fun q hq ↦ hso4 q fun hx ↦ hap q (off_tp (in_wide hq (by decide))) (hfl.1 q hx))
  have htp : reg s3.data .rax - 16#64 = tp := by
    rw [hregs3, hregs2 .rax (by decide), hrax1']; bv_omega
  refine .inr ⟨m4, s4, by omega, hm4M, hp4, hc4, fun h ↦ hd4 (hd3 (hd2 (hd1 h))), hat4, f4, fun q hk hx ↦ ?_,
    hrax4.trans htp, fun g hg ↦ ?_, hdf4.trans (hdf3.trans (hdf2.trans hdf1)), by rw [← htp]; exact hw24⟩
  · have h3 : s3.data.dmem.get? q = s.data.dmem.get? q := by
      by_cases ht : InRange tp 8 q
      · exact absurd ht fun ht ↦ hca q ht hk.toB
      · exact (hkept3 q hk ht).trans (hmem2 q)
    by_cases hf : InRange (sp - 376#64) 128 q
    · obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hf
      have h' : (q - (sp - 376#64)).toNat < 24 ∨ 32 ≤ (q - (sp - 376#64)).toNat := by
        refine Classical.byContradiction fun hc ↦ hx ?_
        rw [he]; unfold InRange at hf ⊢; bv_omega
      rcases h' with h' | h'
      · rw [hk0 q (by rw [he]; unfold InRange at hf ⊢; bv_omega)]; exact h3
      · rw [hk32 q (by rw [he]; unfold InRange at hf ⊢; bv_omega)]; exact h3
    · rw [hso4 q hf]; exact h3
  · by_cases h14 : g = .rsp
    · subst h14
      exact hat4.rsp.trans hat.rsp.symm
    · exact (hregs4 g h14 hg).trans ((hregs3 g).trans ((hregs2 g h14).trans (hregs1 g hg)))

/-- **The loop head from the `Once` word's load (31) to the call of `OnceLock::initialize` (250)**: the word futex
INCOMPLETE `3` (`StartRecord.once`: only this worker initialises its record), so the cold path `.LBB576_54` (247), RDI
the record (R13), RSI the frame's slot at 24; no byte changed; or the start runs at `M`. -/
theorem hd_once (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (htls : StartTlsIn L i (L.tb i)) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kl : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hrn : NoWrap (wp + BitVec.ofNat 64 (workerBytes * num + workerThread)) 12)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s m)
    (hat : HAt kl (sp - 376#64) p 31 s) (f : LhF rt sp (L.tb i) tp p wp num s.data.dmem)
    (hr13 : reg s.data .r13 = wp + BitVec.ofNat 64 num * 24#64)
    (honce : WordAt s.data.dmem (onceAddr wp num) 4 3) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 250 s' ∧ LhF rt sp (L.tb i) tp p wp num s'.data.dmem ∧
        (∀ q, s'.data.dmem.get? q = s.data.dmem.get? q) ∧ reg s'.data .rdi = reg s.data .r13 ∧
        reg s'.data .rsi = sp - 376#64 + BitVec.ofNat 64 24 ∧
        (∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → reg s'.data g = reg s.data g) ∧ s'.data.df = s.data.df := by
  have hfl := stkFrame f.stack (o := 376) (len := 128) (by decide) (by decide)
  have hok : ∀ pc, HeadPc pc → StartPlace lib pc := fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he
  -- 31: the `Once` word's load, read only
  rcases roO_upto_st hsys hsp hlib hy hG hcnt hown (a := onceAddr wp num) (len := 4)
      (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))) (Ok₀ := HeadPc) hok (fun _ _ ↦ trivial)
      (once31_run hkl hat.pc (by
          rw [hr13, show BitVec.ofInt 64 (-8) = 0#64 - 8#64 by decide]
          unfold onceAddr workerBytes workerOnce
          bv_omega) honce.1 (once_noWrap hrn))
      hp hmM hc (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hrax1, hregs1, hdf1, hmem1⟩, hp1, hc1, hd1, -, -⟩
  · exact .inl hrun
  have hat1 : HAt kl (sp - 376#64) p 32 s1 :=
    ⟨hpc1, (hregs1 .rsp (by decide)).trans hat.rsp, (hregs1 .r14 (by decide)).trans hat.r14,
      mp_tr hat.mapped (by decide) fun q _ ↦ hmem1 q⟩
  have hax : reg s1.data .rax = 3#64 := by rw [hrax1, honce.2]
  -- 32 → 247: INCOMPLETE, the cold path
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) hok
      (eventually_keepOk (sOnce3_run hkl hfl.2.2 hat1 hax)) hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hat2, hregs2, hdf2, hfk2⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have hmem2 : ∀ q, s2.data.dmem.get? q = s.data.dmem.get? q := fun q ↦ by
    by_cases hx : InRange (sp - 376#64) 128 q
    · exact (hfk2 q (by rw [BitVec.add_zero]; exact hx)).trans (hmem1 q)
    · exact (hso2 q hx).trans (hmem1 q)
  -- 247 → 250: RDI the record, RSI the frame's slot at 24
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) hok
      (eventually_keepOk (hInit247_run hkl hfl.2.2 hat2)) hp2 hm2M hc2 (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨⟨hat3, hrdi3, hrsi3, hregs3, hdf3, hfk3⟩, hso3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  have hmem3 : ∀ q, s3.data.dmem.get? q = s.data.dmem.get? q := fun q ↦ by
    by_cases hx : InRange (sp - 376#64) 128 q
    · exact (hfk3 q (by rw [BitVec.add_zero]; exact hx)).trans (hmem2 q)
    · exact (hso3 q hx).trans (hmem2 q)
  have f3 := f.off hstk htls hwa hap (X := fun _ ↦ False) (fun _ h ↦ h.elim) (fun q _ _ ↦ hmem3 q)
    (fun _ h ↦ h.elim) (mp_tr f.cnt (by decide) fun q _ ↦ hmem3 q)
  refine .inr ⟨m3, s3, by omega, hm3M, hp3, hc3, fun h ↦ hd3 (hd2 (hd1 h)), hat3, f3, hmem3,
    hrdi3.trans ((hregs2 .r13 (by decide)).trans (hregs1 .r13 (by decide))), hrsi3, fun g ha hd hs ↦ ?_,
    hdf3.trans (hdf2.trans hdf1)⟩
  by_cases hsp' : g = .rsp
  · subst hsp'
    exact hat3.rsp.trans hat.rsp.symm
  · exact (hregs3 g hsp' hd hs).trans ((hregs2 g hsp').trans (hregs1 g ha))

end

end ProverAsm.Threads.Start
