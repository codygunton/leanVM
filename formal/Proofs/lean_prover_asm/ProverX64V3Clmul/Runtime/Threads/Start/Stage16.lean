import ProverX64V3Clmul.Runtime.Threads.Start.Stage15
import ProverX64V3Clmul.Runtime.Threads.Start.ShSegs

/-!
# The start's eighteenth stage: the shim's head (threads, a thread's start)

`adv_atShim`: at the shim's entry (`StartAt.atShim`, stage `17`, RSP `sp - 80`), `shHead_run` pushes the shim's frame
(the 176 bytes at `sp - 248`, in the start's stack region) and copies the closure's 56 bytes at `dp` into it at
`sp - 248 + 64`, up to the spawn hooks' call (23, `StartAt.atHooks`, stage `18`, RDI the copy). It reads the closure's
bytes, kept, and writes the frame alone; the copy's words are `StartClosure`'s (`closure_copy`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- **A copy of the closure's data**: where each of the seven words at `dp'` in `d'` is the word at `dp` in `d`, the
closure's words at `dp` give those at `dp'`, mapped and not wrapping there too. -/
theorem closure_copy {d d' : DataMem} {dp dp' p : BitVec 64} {num : Nat} (h : StartClosure d dp p num)
    (hw : ∀ w < 7, WordAt d' (dp' + BitVec.ofNat 64 (8 * w)) 8 (wordOf d (dp + BitVec.ofNat 64 (8 * w)) 8))
    (hm : Mapped d' dp' 56) (hn : NoWrap dp' 56) : StartClosure d' dp' p num := by
  have hv : ∀ w < 7, ∀ v, WordAt d (dp + BitVec.ofNat 64 (8 * w)) 8 v →
      WordAt d' (dp' + BitVec.ofNat 64 (8 * w)) 8 v := fun w hlt v h ↦ by
    have := hw w hlt
    rwa [h.2] at this
  have h0 := hv 0 (by decide) 0 (by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact h.cap)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0, hv 2 (by decide) 0 h.len, hv 3 (by decide) 0 h.hooks, hv 4 (by decide) _ h.pool,
    hv 5 (by decide) _ h.num, hm, hn⟩

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `17` advances**: the shim's head (`shHead_run`, 0 → 23) on its frame at `sp - 248`, reading the closure's
kept bytes, to the spawn hooks' call (stage `18`, the closure's data copied into the frame), or the start runs at
`M`. -/
theorem adv_atShim (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : LibOffProg lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp) (htls : StartTlsIn L i tb)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i tb box tp dp p wp np nl num) (htbL : tb = (L.tls i).1)
    (hG : Guard r i F R Lg (fun _ ↦ True) n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 17 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @atShim _ _ ks hks common pc rsp rdi df clos hooks current record count dtors =>
  -- the shim's frame: 176 bytes at `sp - 248`, 16-aligned (`sp` is 8 modulo 16)
  obtain ⟨hfr, hmf, hnwf⟩ := stkFrame common.stack (o := 248) (len := 176) (by decide) (by decide)
  have hal : (sp - 248#64).toNat % 16 = 0 := by
    have := common.stack.align
    have hnw := common.stack.noWrap
    unfold NoWrap startDepth startFrames at hnw
    bv_omega
  have hu : Hooks.ShEntry ks (sp - 248#64) dp s := ⟨pc, by rw [rsp]; bv_omega, rdi, hmf⟩
  have hfd : Apart (sp - 248#64) 176 dp 56 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hap _ (ko_dp (LibcWitness.inRange_ofNat hj (by decide))).2 (hfr _ hf)
  have hsh := Hooks.shHead_run hks hal hnwf hu clos.dpMapped clos.dpNoWrap hfd
  -- its reads are kept: the frame (the stack) and the closure's data
  have hKf : ∀ q, InRange (sp - 248#64) 176 q → StartKept L i box tp dp p wp np nl num q := fun q hq ↦
    .inl (hstk q (hfr q hq))
  have hK : ∀ q, InRange (sp - 248#64) 176 q ∨ InRange dp 56 q → StartKept L i box tp dp p wp np nl num q :=
    fun q hq ↦ hq.elim (hKf q) fun h ↦ .inr (.inr (.inl h))
  rcases frun_upto hsys hsp hy hap hfr hG hcnt hown
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (KeptIn.a.sub q (hK q h))) (fun _ h ↦ h))
        (eventually_stepP_ok (W' := fun _ ↦ False) (wl := allAddrs) (Ok := StartPlace lib) hlib
          (fun _ h ↦ CodePc.prog h) hy (fun q hq ↦ hq.elim (hK q) (hKf q))
          (fun q hq ↦ .inl (hstk q (hfr q hq)))
          (DtorsWhole.apart fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq)) (fun q _ ↦ Site.mem_allAddrs q)
          (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfr q hin))) hF) (· hin))
          (fun _ h ↦ .inr (.inl h)) (fun _ _ ↦ trivial) (eventually_keepOk hsh)))
      hp hmM count with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hSh, hrdi, -, -, -, -, -, -, -, hdf2, hcopy⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  -- the facts at the hooks' call: the memory is the entry's off the frame, the copy in it
  obtain ⟨common2, hooks2, record2, current2⟩ :=
    factsC_frame htls hwa hap hfr hso2 hSh.mapped common hooks record current
  have clos2 : StartClosure s2.data.dmem (sp - 248#64 + 64#64) p num :=
    closure_copy clos hcopy
      (fun j hj ↦ by
        have := hSh.mapped (64 + j) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
      (by unfold NoWrap; bv_omega)
  exact .inr (.inr ⟨18, s2, m2, by decide, hm2, hm2M, hp2,
    StartAt.atHooks hks common2 hSh.pc hSh.rsp hrdi (hdf2.trans df) clos2 hooks2 current2 record2 hc2 (hd2 dtors)⟩)

end

end ProverAsm.Threads.Start
