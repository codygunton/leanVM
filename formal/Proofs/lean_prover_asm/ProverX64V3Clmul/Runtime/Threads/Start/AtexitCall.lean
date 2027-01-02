import ProverX64V3Clmul.Runtime.Threads.Start.SiteLib

/-!
# A library call that may end the process, at a call site (threads, a thread's start)

`lib_atF` is `lib_at` for a call whose contract is `LibCallAt … ∧ FatalEnd …` (`__cxa_thread_atexit_impl`, reached
by `register`'s tail jump): its step ends at `LibBack` or at one of the contract's fatal ends (`CallFatal`: the
library's `abort`, its return address within the call's stack, `callStk`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

/-- **A fatal end of a call from the site `u`** (its stack budget `B`): the library's `abort` (`FatalStop lib`), its
return address's 8 bytes within the call's stack (`callStk`). -/
def CallFatal [Host] (lib : Int64 → Prop) (B : Nat) (u : MachineData) (st : MachineState) : Prop :=
  FatalStop lib st ∧ ∀ j < 8, callStk u B (rspOf st.data + BitVec.ofNat 64 j)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}
  {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat} {rt : Runtime}
  {k j : Nat} {b : BitVec 64} {n o : Nat} {u st : MachineState}

/-- **`lib_at` for a call that may end the process**: the contract is `LibCallAt … ∧ FatalEnd …` (`hcall`), the
fatal ends' named writes those of its returns (`Wl g`). Its step ends at `LibBack` (as `lib_at`'s) or at a fatal end
of the call (`CallFatal`). -/
theorem lib_atF {Bl : G → BitVec 64 → Nat → Prop} {Kl : G → Nat → Prop}
    {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label} {Wn : BitVec 64 → Prop}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hl : lib (Kraken.label! l)) (hsys : Kraken.label! l ≠ Kraken.label! "syscall")
    (hcall : ∀ g (s : MachineState), Lg g → s.pc = Kraken.label! l →
      (∀ q, Call.wr tb g s q → libWr rt (Wl g) s.data q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g s Q ∧
          FatalEnd rt Call lib Bl Kl (Wl g) g s Q →
        Call.call tb g s Q) ∧
      (Call.call tb g s (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = s.data.fsBase ∧ ∀ Q, Call.call tb g s Q → Q g' st'))
    (hspw : ∀ g (s : MachineState) g' st' o, s.pc = Kraken.label! l → ¬ Spawn tb g s g' st' o)
    (hok : ∀ g, Lg g → Call.ok g) (hown : ∀ g q, StkOf L i q → ¬ Call.own g q) (hRel : ∀ g m q, ¬ Rel g m q)
    (hkeep : ∀ g g' m m', Post g g' m m' → ∀ q, Call.own g q → Call.own g' q)
    (hF : ∀ q, F q → ¬ callStk u.data rt.budget q)
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o (Kraken.label! l) u st)
    (hRWo : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Rl g (view st d).data q ∨ Wl g (view st d).data q →
      ¬ Call.own g q)
    (hWn : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Wl g (view st d).data q → Wn q)
    (hWnF : ∀ q, F q → ¬ Wn q) (hWnO : ∀ g, Lg g → ∀ q, Wn q → ¬ Call.own g q)
    (hPre : ∀ g d, Lg g → R st.data.dmem d → Pre g (view st d).data)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    StepAt lib Call Spawn tb F R Lg st (fun s ↦ LibBack k j rt.budget u.data (StkOf L i) Wn (fun m' ↦
      (∀ r, calleeSaved r = true → reg m' r = reg u.data r) ∧ m'.df = false ∧
      (∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
      ∃ g g' m, Lg g ∧ (∀ r, r ≠ .rsp → reg m r = reg u.data r) ∧ Post g g' m m') s ∨
      CallFatal lib rt.budget u.data s) := by
  have hpc : st.pc = Kraken.label! l := hce.1
  have hrv : ∀ d, rspOf (view st d).data = rspOf u.data - 8#64 := fun _ ↦ hce.2.2.1
  -- its writes: the call's stack and the named writes
  have hwr : ∀ g d, Lg g → R st.data.dmem d → ∀ q, libWr rt (Wl g) (view st d).data q →
      callStk u.data rt.budget q ∨ Wn q :=
    fun g d hg hd q hq ↦ by
      rcases hq with hq | hq
      · exact .inl (scratch_callStk (hrv d) hq)
      · exact .inr (hWn g d hg hd q hq)
  refine stepAt_libF (Rl := Rl) (Wl := Wl) (Rel := Rel) (Pre := Pre) (Post := Post)
    (Wr := fun q ↦ callStk u.data rt.budget q ∨ Wn q) (wl := allAddrs) (hpc ▸ hl) (hpc ▸ hsys) hpc
    (fun g d g' st' o _ _ ↦ hspw g _ g' st' o hpc)
    (fun g d hg hd ↦ have h := hcall g (view st d) hg hpc
      ⟨fun q hq ↦ hwr g d hg hd q (h.1 q hq), h.2.1, h.2.2⟩)
    (fun g d hg hd ↦ libPre_at hy hok hown hs hce hRWo hPre hKi g d hg hd)
    hwr (fun q _ ↦ Site.mem_allAddrs q) (fun q hq h ↦ h.elim (hF q hq) (hWnF q hq))
    (fun g hg q hq ↦ hq.elim (fun h ↦ hown g q (hs.stk q h)) (hWnO g hg q))
    (fun g d g' m' _ _ h ↦ hkeep g g' _ m' h) (fun g d g' st' hg hd hr ↦ ?_)
    (fun g d st' _ _ hfs hsr ↦ .inr ⟨hfs, fun j hj ↦ (scratchRet_callStk (hrv d)).1 (hsr j hj)⟩) hy.refl hy.lib
  -- its return, as `lib_at`'s
  obtain ⟨hpc', hrsp, hso, ⟨hsv, hko⟩, -, hdf, hpost⟩ := hr
  have hB := hs.budget
  have hmap : ∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome := fun q hq hu ↦
    hko q (fun h ↦ h.elim (hown g' q hq) (hRel g _ q)) (hs.view_isSome hy hce hd hq hu hKi)
  refine .inl ⟨hpc'.trans (hs.view_ret hy hce hd hKi), by rw [hrsp, hrv d]; bv_omega,
    fun q hq hc hw ↦ ?_, fun q hq _ hu ↦ hmap q hq hu, fun r hr ↦ ?_, hdf, hmap, g, g', (view st d).data, hg,
    fun r hr ↦ hce.2.2.2.1 r hr, hpost⟩
  · rw [hso q ?_]
    · exact hs.view_get hy hce hd hq hc hKi
    rintro ((hsc | hwl) | ho | ho)
    · exact hc (scratch_callStk (hrv d) hsc)
    · exact hw (hWn g d hg hd q hwl)
    · exact hown g q hq ho
    · exact hown g' q hq ho
  · have hne : r ≠ .rsp := by rintro rfl; exact absurd hr (by decide)
    exact (hsv r hr).trans (hce.2.2.2.1 r hne)

end

end ProverAsm.Threads.Start
