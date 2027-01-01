import ProverX64V3Clmul.Runtime.Threads.Start.HeadKit
import ProverX64V3Clmul.Runtime.Threads.Start.HeadSegs
import ProverX64V3Clmul.Runtime.Threads.Start.HeadAccess

/-!
# The start's twenty-fourth stage, first part: the loop head's stores and the record's address (threads, a
thread's start)

`hd_arr`: back from `__tls_get_addr` at the loop head's 12 (`StartAt.atHd12`'s facts), its frame the 128 bytes at
`sp - 376`: `WORKER_ID`'s store (12, `tls12_run`, the worker's number), `IN_TASK`'s (13, `tls13_run`, `1`), and the
walk that reads the pool's two words of the workers' array (`sArrW_run`: the number below the array's length, R13
the record 8 below its `Once` word, the frame's word at 56 three times the number), to `CURRENT`'s load (24). Or the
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

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **The loop head from 12 to `CURRENT`'s load (24)**: `WORKER_ID` and `IN_TASK` stored, the bounds check, R13 the
record, or the start runs at `M`. -/
theorem hd_arr (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (htls : StartTlsIn L i (L.tls i).1) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tls i).1 box tp dp p wp np nl num)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kl : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hpn : NoWrap (p + BitVec.ofNat 64 poolWorkers) 16)
    {s : MachineState} {m : Nat} (hmM : m ≤ M)
    (hp : SPos r i n (L.tls i).1 F (StartRd L i box tp dp p wp np nl num) R s m)
    (f : LhF rt sp (L.tls i).1 tp p wp num s.data.dmem) (hpc : s.pc = Host.addrOf (kl + 12))
    (hrsp : rspOf s.data = sp - 376#64) (hr14 : reg s.data .r14 = p)
    (hrbx : reg s.data .rbx = BitVec.ofNat 64 num) (hrax : reg s.data .rax = (L.tls i).1)
    (hdf : s.data.df = false) (honce : WordAt s.data.dmem (onceAddr wp num) 4 3) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ SPos r i n (L.tls i).1 F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        HAt kl (sp - 376#64) p 24 s' ∧ LhF rt sp (L.tls i).1 tp p wp num s'.data.dmem ∧
        WordAt s'.data.dmem (blockOf (L.tls i).1 (addrOf workerIdDtpoffLabel)) 8 num ∧
        WordAt s'.data.dmem (blockOf (L.tls i).1 (addrOf inTaskDtpoffLabel)) 1 1 ∧
        WordAt s'.data.dmem (onceAddr wp num) 4 3 ∧ reg s'.data .rax = (L.tls i).1 ∧
        reg s'.data .r15 = (L.tls i).1 ∧ reg s'.data .r13 = wp + BitVec.ofNat 64 num * 24#64 ∧
        s'.data.df = false ∧ WordAt s'.data.dmem (sp - 376#64 + BitVec.ofNat 64 56) 8 (3 * num % 2 ^ 64) := by
  obtain ⟨nA, hlenA, hnA⟩ := f.len
  have hn64 : nA < 2 ^ 64 := hlenA.2 ▸ wordOf_lt8 _ _
  have hnum : num < 2 ^ 64 := by omega
  have hfl := stkFrame f.stack (o := 376) (len := 128) (by decide) (by decide)
  have hok : ∀ pc, HeadPc pc → StartPlace lib pc := fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he
  -- 12: `WORKER_ID`
  have hid : ∀ q, InRange (blockOf (L.tls i).1 (addrOf workerIdDtpoffLabel)) 8 q →
      InRange (L.tls i).1 (L.tls i).2 q := tls_in htls workerId_mem
  rcases wordO_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tls i).1 (addrOf workerIdDtpoffLabel)) (len := 8) (fun q hq ↦ .inr (.inl (hid q hq)))
      (fun q hq ↦ .inr (.inl (hid q hq))) (tls_dtors' hwa workerId_mem) (Ok₀ := HeadPc)
      (fun _ h ↦ h.prog) hok (fun _ _ ↦ trivial)
      (tls12_run hkl hpc (by rw [hrax]; rfl) (tls_map f.tlsMap workerId_mem).1 (tls_map f.tlsMap workerId_mem).2)
      hp hmM hc
      (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨hpc1, hw1, hregs1, hdf1, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  have f1 := f.off hstk htls hwa hap (X := InRange (blockOf (L.tls i).1 (addrOf workerIdDtpoffLabel)) 8)
    (fun q hq ↦ .inr (.inr (.inl (.inl hq)))) (fun q _ hx ↦ hso1 q hx)
    (fun q hq ↦ by
      obtain ⟨he, hlt⟩ := LibcWitness.eq_add_of_inRange hq
      rw [he]; exact hw1.1 _ hlt)
    (mp_tr f.cnt (by decide) fun q hq ↦ hso1 q fun hx ↦ tls_tp hwa workerId_mem q hx (in_wide hq (by decide)))
  have id1 : WordAt s1.data.dmem (blockOf (L.tls i).1 (addrOf workerIdDtpoffLabel)) 8 num := by
    have h := hw1
    rwa [hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnum] at h
  have once1 := wa_off hso1 (by decide) (fun q hq hx ↦ rec_tls hwa workerId_mem q hx (.inr hq)) honce
  -- 13: `IN_TASK`
  have hit : ∀ q, InRange (blockOf (L.tls i).1 (addrOf inTaskDtpoffLabel)) 1 q →
      InRange (L.tls i).1 (L.tls i).2 q := tls_in htls inTask_mem
  rcases wordO_upto hsys hsp hlib hy hG hcnt hown hFW hca
      (a := blockOf (L.tls i).1 (addrOf inTaskDtpoffLabel)) (len := 1) (fun q hq ↦ .inr (.inl (hit q hq)))
      (fun q hq ↦ .inr (.inl (hit q hq))) (tls_dtors' hwa inTask_mem) (Ok₀ := HeadPc)
      (fun _ h ↦ h.prog) hok (fun _ _ ↦ trivial)
      (tls13_run hkl hpc1 (by rw [hregs1, hrax]; rfl) (tls_map f1.tlsMap inTask_mem).1
        (tls_map f1.tlsMap inTask_mem).2)
      hp1 hm1M hc1 (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hpc2, hw2, hregs2, hdf2, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  have f2 := f1.off hstk htls hwa hap (X := InRange (blockOf (L.tls i).1 (addrOf inTaskDtpoffLabel)) 1)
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
      (fun q hq ht ↦ hap q (off_tp (in_wide ht (by decide))) (hfl.1 q hq)) (Ok₀ := HeadPc) (fun _ h ↦ h.prog) hok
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

end

end ProverAsm.Threads.Start
