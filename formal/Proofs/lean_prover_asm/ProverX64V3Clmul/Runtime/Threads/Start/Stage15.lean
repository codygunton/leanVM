import ProverX64V3Clmul.Runtime.Threads.Start.Stage14
import ProverX64V3Clmul.Runtime.Threads.Start.Call68

/-!
# The start's seventeenth stage: the call through the closure's vtable (threads, a thread's start)

`adv_at67`: back from the box's `free` (67, `StartAt.at67`, stage `16`), `clos_run` brings the thread to the call
through the closure's vtable (68, RDI the closure's data), and the call (`call68_image`: the vtable's `call_once` slot
holds the shim, `ThreadImage`) lands at the shim's entry (`StartAt.atShim`, stage `17`). Both run on `thread_start`'s
frame within the rely that keeps `StartKept` (the box is freed), the vtable read from the image's words.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-- The image's words are kept after the box's free. -/
theorem image_kept [Kraken.Labels] {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
    {q : BitVec 64} (h : StartImage q) : StartKept L i box tp dp p wp np nl num q :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- **Stage `16` advances**: `clos_run` (67 → 68) and the call through the closure's vtable to the shim's entry
(stage `17`, the shim placed at `ks`), or the start runs at `M`. -/
theorem adv_at67 (hsys : lib (Kraken.label! "syscall"))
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
    {ks : Nat} (hshim : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks) :
    Advance r i n tb F (StartRd L i box tp dp p wp np nl num) (fun _ ↦ R) rt sp box tp dp p wp np x0 num nl o
      M 16 := by
  subst htbL
  intro s m hmM hp hs
  cases hs with
  | @at67 _ _ k hpl common pc rsp rbp r12 r14 r15 df clos hooks current record count dtors =>
  obtain ⟨hfr, hmf, hnwf⟩ := tFrame common.stack
  have hT : ThreadStart.TAt k (sp - 80#64) 67 s := ⟨pc, rsp, rbp, hmf⟩
  -- 67 → 68, on the frame
  rcases fr_upto hsys hsp hlib hy hG hcnt hown hFW hstk hap hfr (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (eventually_keepOk (ThreadStart.clos_run hpl hnwf hT)) hp hmM count (hKi := KeptIn.a) with
    hrun | ⟨m1, s1, hm1, hm1M, ⟨⟨hT68, hsv1, hrdi1, hdf1⟩, hso1⟩, hp1, hc1, hd1⟩
  · exact .inl hrun
  obtain ⟨common1, -, -, -⟩ := factsC_frame htls hwa hap hfr hso1 hT68.mapped common hooks record current
  -- the call through the vtable: the image's slot, the vtable kept and off the frame
  have hr8 : rspOf s1.data - 8#64 = sp - 80#64 := by rw [hT68.rsp]; bv_omega
  have hvK : ∀ q, InRange (addrOf startVtableLabel) 32 q → KO L i box tp dp p wp np nl num q := fun q hq ↦
    ko_img (.inr (.inr (.inl hq)))
  have hfv : Apart (sp - 80#64) 88 (addrOf startVtableLabel) 32 :=
    apart_of_not (by decide) (by decide) fun j hj hf ↦
      hap _ (hvK _ (LibcWitness.inRange_ofNat hj (by decide))).2 (hfr _ hf)
  have hc68 := ThreadStart.call68_image hpl hT68.pc (hsv1.2.1.trans r12) common1.image common1.roMapped.2.1
    common1.roMapped.2.2 (by rw [hr8]; exact hT68.mapped) (by rw [hr8]; exact hnwf) (by rw [hr8]; exact hfv)
  rw [hr8] at hc68
  have hKf : ∀ q, InRange (sp - 80#64) 88 q → StartKept L i box tp dp p wp np nl num q := fun q hq ↦
    .inl (hstk q (hfr q hq))
  have hK : ∀ q, InRange (addrOf startVtableLabel) 32 q ∨ InRange (sp - 80#64) 88 q →
      StartKept L i box tp dp p wp np nl num q := fun q hq ↦
    hq.elim (fun h ↦ image_kept (.inr (.inr (.inl h)))) (hKf q)
  rcases frun_upto hsys hsp hy hap hfr hG hcnt hown
      (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
          (fun q h ↦ .inl (KeptIn.a.sub q (hK q h))) (fun _ h ↦ h))
        (eventually_stepP_ok (W' := fun _ ↦ False) (wl := allAddrs) (Ok := StartPlace lib) hlib
          (fun _ h ↦ CodePc.prog h) hy (fun q hq ↦ hq.elim (hK q) (hKf q))
          (fun q hq ↦ .inl (hstk q (hfr q hq)))
          (DtorsWhole.apart fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq)) (fun q _ ↦ Site.mem_allAddrs q)
          (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfr q hin))) hF) (· hin))
          (fun _ h ↦ .inr (.inl h)) (fun _ _ ↦ trivial) (eventually_keepOk hc68)))
      hp1 hm1M hc1 with
    hrun | ⟨m2, s2, hm2, hm2M, ⟨⟨hpc2, -, hrsp2, hreg2, hdf2, hfm2⟩, hso2⟩, hp2, hc2, hd2⟩
  · exact .inl hrun
  -- the facts at the shim's entry: its memory is the site's off the frame
  have hso : SameOutside s.data.dmem s2.data.dmem (InRange (sp - 80#64) 88) := fun q hq ↦
    (hso2 q hq).trans (hso1 q hq)
  obtain ⟨common2, hooks2, record2, current2⟩ :=
    factsC_frame htls hwa hap hfr hso hfm2 common hooks record current
  have clos2 := closure_trX factsOff_none (fun q hq _ ↦ hso q fun hf ↦ hap q hq.2 (hfr q hf)) clos
  have hpc0 : s2.pc = Host.addrOf (ks + 0) :=
    hpc2.trans (hshim.label (by decide +kernel :
      ProverX64V3Clmul.Pool.Closure0Closure1Shim.code[0]? = some (.label startCallLabel)))
  exact .inr (.inr ⟨17, s2, m2, by decide, by omega, hm2M, hp2,
    StartAt.atShim hshim common2 hpc0 hrsp2 ((hreg2 .rdi (by decide)).trans (hrdi1.trans r14))
      (hdf2.trans (hdf1.trans df)) clos2 hooks2 current2 record2 hc2 (hd2 (hd1 dtors))⟩)

end

end ProverAsm.Threads.Start
