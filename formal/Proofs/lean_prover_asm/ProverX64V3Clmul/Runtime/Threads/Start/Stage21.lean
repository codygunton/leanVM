import ProverX64V3Clmul.Runtime.Threads.Start.Stage20
import ProverX64V3Clmul.Runtime.Threads.Start.Segs
import ProverX64V3Clmul.Runtime.Threads.Start.ShSegs

/-!
# The start's twenty-second stage: from the shim into the pool's loop (threads, a thread's start)

`adv_atSh24`: back from the spawn hooks at the shim's 24 (`StartAt.atSh24`, stage `21`), the shim's frame the 176
bytes at `sp - 248`: the walk to the loop's call (`shLoop_run`: RDI the pool, RSI the worker's number, the copy of
the closure's words at 32 and 40), the call at 26 (`plt_callOk`, `shLoop26`; the return address at `sp - 256`), and
the loop head's prologue (`sHead_run`, its frame the 128 bytes at `sp - 376`) to its call of `__tls_get_addr` (11,
`StartAt.atHd11`, stage `22`). Or the start runs at `M`.

The loop head's places are not `startCodes`' (`CodePc`) but `HeadPc`'s; `frO_upto` is `fr_upto` for a walk at any
places of the program that are places of the start.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- A place of the loop head is a place of the program. -/
theorem HeadPc.prog [Host] {pc : Int64} (h : HeadPc pc) : ProgPc pc :=
  let ⟨k, j, hp, hj, he⟩ := h
  ⟨_, k, j, hp, by rw [loop_len]; rcases hj with h | h <;> omega, he⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **A walk on a frame in the start's stack region, up to `M`** (`fr_upto` at any places `Ok₀` of the program that
are places of the start): the start runs at `M`, or reached the walk's end at a fresh moment `m'`, the count on the
view its `v` plus the others', and `DTORS` still set on the view if it was. -/
theorem frO_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {b : BitVec 64} {len : Nat}
    (hfr : ∀ q, InRange b len q → StackReg rt sp q) {Ok₀ : Int64 → Prop} (hprog : ∀ pc, Ok₀ pc → ProgPc pc)
    (hpl : ∀ pc, Ok₀ pc → StartPlace lib pc) {Q : MachineState → Prop} {s : MachineState} {m : Nat}
    (h : Eventually (fun s P ↦ Sym.step1Acc (InRange b len) (InRange b len) Host.exe s P ∧ Ok₀ s.pc) Q s)
    (hp : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s m) (hmM : m ≤ M) {v : Nat}
    (hc : WordAt ((r.s m).view (arch lib Call Spawn) i) tp 8 (v + o m))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s' m' ∧
        WordAt ((r.s m').view (arch lib Call Spawn) i) tp 8 (v + o m') ∧
        (¬ WordAt ((r.s m).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m').view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) := by
  rcases frame_keep (hKi := hKi) hsys hsp r i n hlib hy hG (b := b) (len := len) (fun q hq ↦ hstk q (hfr q hq))
      (fun q hF hq ↦ hFW q (.inl (hstk q (hfr q hq))) hF) (fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq))
      (Ok := StartPlace lib) hprog hpl (fun _ _ ↦ trivial) h hp hmM with
    hrun | ⟨m', s', hm, hm', hQ, hp', hq', -, hst⟩
  · exact .inl hrun
  have hcd := carry_upto hy hG hcnt hown
    (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf))
    (fun q hq ↦ .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)) hp hm hm' hp' hq' hst hc
  exact .inr ⟨m', s', hm, hm', hQ, hp', hcd.1, hcd.2⟩

/-- **Stage `21` advances**: from the shim's 24, the call of the pool's loop (26) and the loop head's prologue, to its
call of `__tls_get_addr` (11, stage `22`), or the start runs at `M`. -/
theorem adv_atSh24 (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {kl : Nat} (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 21 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atSh24 _ _ ks hks common pc rsp df clos current record count dtors =>
  have hnw := common.stack.noWrap
  unfold NoWrap startDepth startFrames at hnw
  have hal : (sp - 248#64).toNat % 16 = 0 := by have := common.stack.align; bv_omega
  -- 24 → 26: the shim's frame
  have hsh := stkFrame common.stack (o := 248) (len := 176) (by decide) (by decide)
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hsh.1 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (Hooks.shLoop_run hks hal hsh.2.2 ⟨pc, rsp, hsh.2.1⟩)) hp hmM count (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hat1, -, hrdi1, hrsi1, hdf1⟩, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  obtain ⟨common1, record1, current1⟩ := factsD_frame htls hwa hap hsh.1 hso1 hat1.mapped common record current
  have hp1' : reg s1.data .rdi = p := by
    rw [hrdi1, show sp - 248#64 + 96#64 = sp - 248#64 + 64#64 + 32#64 by bv_omega, clos.pool.2]; simp
  have hn1 : reg s1.data .rsi = BitVec.ofNat 64 num := by
    rw [hrsi1, show sp - 248#64 + 104#64 = sp - 248#64 + 64#64 + 40#64 by bv_omega, clos.num.2]
  -- 26: the call of the loop
  obtain ⟨hfr0, hmf0, hnwf0⟩ := stkFrame common1.stack (o := 256) (len := 184) (by decide) (by decide)
  have hrsp1 : rspOf s1.data = sp - 256#64 + BitVec.ofNat 64 8 := by rw [hat1.rsp]; bv_omega
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr0 (Ok₀ := CodePc) (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (plt_callOk hks shLoop26 callLeaf_loop26 (Nat.le_refl _) hat1.pc hrsp1 hmf0 hnwf0 (codeOk hks)) hp1 hm1M hc1
      (hKi := KeptIn.a) with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨hpc2, -, hrsp2, hregs2, hdf2, hso2, -, hmf2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  obtain ⟨common2, record2, current2⟩ := factsD_frame htls hwa hap hfr0 hso2 hmf2 common1 record1 current1
  -- 0 → 11: the loop head's prologue
  have hfl := stkFrame common2.stack (o := 376) (len := 128) (by decide) (by decide)
  rcases frO_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfl.1 (Ok₀ := HeadPc) (fun _ h ↦ h.prog)
      (fun _ ⟨k, j, hp, hj, he⟩ ↦ place_head hp hj he)
      (eventually_keepOk (sHead_run hkl hfl.2.2 (hpc2.trans (hkl.label (j := 0) rfl))
        (by rw [hrsp2, hat1.rsp]; bv_omega) hfl.2.1)) hp2 hm2M hc2 (hKi := KeptIn.a) with
    hrun | ⟨m3, s3, hm3, hm3M, ⟨⟨hat3, hrbx3, hrdi3, hdf3, -⟩, hso3⟩, hp3, hc3, hd3⟩
  · exact .inl hrun
  obtain ⟨common3, record3, current3⟩ := factsD_frame htls hwa hap hfl.1 hso3 hat3.mapped common2 record2 current2
  exact .inr (.inr ⟨22, s3, m3, by decide, by omega, hm3M, hp3,
    StartAt.atHd11 hkl common3 hat3.pc hat3.rsp (hat3.r14.trans ((hregs2 .rdi (by decide)).trans hp1'))
      (hrbx3.trans ((hregs2 .rsi (by decide)).trans hn1)) hrdi3 (hdf3.trans (hdf2.trans (hdf1.trans df)))
      current3 record3 hc3 (hd3 (hd2 (hd1 dtors)))⟩)

end

end ProverAsm.Threads.Start
