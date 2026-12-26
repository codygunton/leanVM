module

public import ProverAsm.Runtime.X64.Worker.Frame
public import ProverAsm.Runtime.X64.Worker.RegisterIn
public import ProverAsm.Runtime.X64.GotSlots

/-!
# The start's library calls, cut by cut

`Ok.run`: a run that returns as a library call does (`LibPost`), then the rest from its return, where the caller has
back its registers and its bytes (`Back`). Its instances: `Ok.tls` (`__tls_get_addr`, which returns this thread's block)
and `Ok.register` (`register`, from `register_thread`).
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

@[expose] public section

/-- **What a caller has back** at `st`, from a call entered at `m` with `S` bytes of stack: it is at the return address,
the return address popped, with its callee-saved registers and its bytes `M` off the scratch stack. -/
structure Back (M : BitVec 64 → Prop) (S : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  saved : ∀ r, calleeSaved r = true → reg st.data r = reg m r
  same : ∀ q, M q → ¬ scratch m S q → st.data.dmem.get? q = m.dmem.get? q

end

public section

section
variable [Kraken.Labels] {rt : Runtime}

/-- The return of a runtime call that is given nothing. -/
theorem LibPost.of_rt {S : Nat} {σ : RtState} {Q : MachineData → MachineData → Prop} {m m' : MachineData}
    (h : ∃ σ', RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') (hQ : Q m m')
    (hdf : m'.df = false) : LibPost rt S σ (fun _ ↦ False) Q m m' := by
  obtain ⟨σ', hp, hl, hh⟩ := h
  exact ⟨⟨σ', hp, fun p hp' ↦ (hp.2.2.2.2.1 p hp').imp id fun h ↦ h.elim id False.elim, hl⟩, hh, hQ, hdf⟩

end

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {S : Nat} {tb : BitVec 64} {Post : OneThread X → Prop}

/-- **A run that returns as a library call does**, then the rest from its return. -/
theorem Ok.run (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hk : Stk M c.st.data S)
    {Q : MachineData → MachineData → Prop}
    (hr : Eventually (ThreadStep Host.exe rt Pk tb (fun q ↦ M q ∨ H.ro q) M)
      (RetOf (LibPost rt S c.rt (fun _ ↦ False) Q) c.st.data) c.st)
    (cont : ∀ s c', Q c.st.data s.data → Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → Back M S c.st.data c'.st →
      Runs rt Pk tb H I J Post c') : Runs rt Pk tb H I J Post c := by
  refine h.cut hs hK (Q := RetOf (LibPost rt S c.rt (fun _ ↦ False) Q) c.st.data)
    (hr.monoR fun s hs' ↦ .inr ⟨Ok.adv_lib (fun q hq ↦ hq.elim (fun hq ↦ hk.own q ?_) False.elim) hs'.2.2, hs'⟩)
    fun s c' hs' hc' ha ↦ ?_
  · have h1 := hk.le
    have h2 := hk.top
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff h1] at hq
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff h1 h2]
    omega
  · have hs2 := hs'
    obtain ⟨h1, h2, ⟨σ', hp, -⟩, -, hQ, -⟩ := hs2
    refine cont s c' hQ hc' ha ⟨ha.pc.trans h1, ?_, fun r hr' ↦ ?_, fun q hq hq' ↦
      (ha.mem q hq).trans (lib_get h hs' (.inl hq) hq' id)⟩
    · show c'.st.data.regs.get64 .rsp = _
      rw [ha.regs]
      exact h2
    · show c'.st.data.regs.get64 r = _
      rw [ha.regs]
      exact hp.1.1 r hr'

/-- **`__tls_get_addr`**, called through its linkage table entry for the read-only `tls_index` at `a`, whose offset word
is `o`: RAX is `o` bytes into this thread's block. -/
theorem Ok.tls (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hB : rt.budget ≤ S)
    (hk : Stk M c.st.data S) (hpc : c.st.pc = Kraken.label! "__tls_get_addr@PLT") {a : BitVec 64} {o : Nat}
    (ha : reg c.st.data .rdi = a) (hro : ∀ q, InRange a 16 q → H.ro q) (hnw : NoWrap a 16)
    (ho : WordAt d1 (a + 8#64) 8 o)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Back M S c.st.data c'.st →
      reg c'.st.data .rax = tb + BitVec.ofNat 64 o → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hin : ∀ i < 16, InRange a 16 (a + BitVec.ofNat 64 i) := fun i hi ↦ Hrk.inRange_at hnw hi
  have ho' : wordOf c.st.data.dmem (a + 8#64) 8 = o := (ho.of_agree fun i hi ↦ h.ro _ (hro _ (by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hin _ (by omega)))).2
  refine h.run hs hK hk (Q := fun _ m' ↦ reg m' .rax = tb + BitVec.ofNat 64 o)
    (.step _ _ (.inr (.inl
    (.inl ⟨S, c.rt, ⟨hB, hs.pre _⟩, hpc, h.rtPre hs hk.le hk.top hk.own, ?_, ha ▸ hnw, h.df, fun q hq ↦ ?_,
      hk.own, fun s hs' ↦ hs'⟩))) fun s ⟨h1, h2, ⟨σ', hp, hl, hx, hh⟩, hdf⟩ ↦ .done _ ⟨h1, h2, ?_⟩)
    fun s c' hQ hc' ha' hb ↦ cont c' hc' hb ?_
  · rw [ha]
    exact fun i hi ↦ (h.mem _ (.inr (.inl (hro _ (hin i hi))))).1
  · rw [ha] at hq
    exact hq.imp (hk.own q) (hro q)
  · exact LibPost.of_rt ⟨σ', hp, hl, hh⟩ (by rw [hx, ha, ho']) hdf
  · show c'.st.data.regs.get64 .rax = _
    rw [ha'.regs]
    exact hQ

/-- **`register`**, called with `S + 56` bytes of stack: it registers a destructor with the C library, and gives nothing
of it back. -/
theorem Ok.register (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code k) (hB : rt.budget ≤ S)
    (hk : Stk M c.st.data (S + 56))
    (hpc : c.st.pc = Kraken.label! ProverX64V3Clmul.Runtime.Register.entryLabel)
    (hslot : ∀ i < 8, H.ro (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i))
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → Back M (S + 56) c.st.data c'.st → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hpre := h.rtPre hs hk.le hk.top hk.own
  have hgot := (hpre.gotAt (syms := ["__cxa_thread_atexit_impl"]) (by decide) (areas := []) (by simp)).1
  have hr := ProverX64V3Clmul.Runtime.Register.register_thread hp ⟨hB, hs.pre _⟩ (Pk := Pk) (tb := tb) (σ := c.rt)
      (m := c.st.data)
    ⟨hpre, h.df, hgot, hnz⟩ (Rd := fun q ↦ M q ∨ H.ro q) (Wr := M) (fun q hq ↦ ⟨.inl (hk.own q hq), hk.own q hq⟩)
    fun i hi ↦ .inr (hslot i hi)
  rw [← hpc] at hr
  exact h.run hs hK hk (Q := fun _ _ ↦ True)
    (hr.monoR fun s ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, LibPost.of_rt h3 trivial h4⟩) fun _ c' _ hc' _ hb ↦ cont c' hc' hb

end

end

end ProverAsm.Runtime.Worker
