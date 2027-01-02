import ProverX64V3Clmul.Runtime.Threads.Start.SiteCalls

/-!
# The library's step at a call site of the start (threads, a thread's start)

`Start/SiteCalls.lean`'s `got_then` and `plt_then` take the library's step at every state the call instruction can
reach (`CallEnd`). Here is that step, by the call's contract, with the contract's premises (`LibPre`) from the site:

- `lib_at`: a call whose contract cut to its label is one `LibCallAt` (`StartCalls`' entries and `free`);
- `tls_at`: `__tls_get_addr` (`TlsCalls`), which may also write the thread's `errno` word.

Both take, at the site `u` (the segment's leaf before the call instruction): RSP 16-aligned, the direction flag clear,
the call's stack (the `rt.budget` bytes below the return address and the return address) mapped and in the thread's
stack (`StartStackIn`'s), which no state of the library owns (`OwnApart`). The library is in order in every state of
`Lg` (`ok`). Each returns to `LibBack`: at the return address `j + 1`, RSP as at the site, the callee-saved registers
and every byte of the thread's stack outside the call's stack and its named writes as at the site, the stack's mapped
bytes still mapped, the direction flag clear, and the contract's guarantee.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt)

/-- The call's stack from the site `u`: the `B` bytes below the return address and the return address's 8. -/
def callStk (u : MachineData) (B : Nat) (q : BitVec 64) : Prop :=
  InRange (rspOf u - BitVec.ofNat 64 (B + 8)) (B + 8) q

/-- **Where a library call returns to** (called at directive `j` of a function placed at `k`, from the site `u`, its
stack budget `B`): the return address, RSP as at the site, every byte of the thread's stack `Stk` outside the call's
stack (`callStk`) and the named writes `Wn` kept and its mapped bytes still mapped, and the contract's guarantee `Q`
on the new data. -/
structure LibBack [Host] (k j : Nat) (B : Nat) (u : MachineData) (Stk Wn : BitVec 64 → Prop)
    (Q : MachineData → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + (j + 1))
  rsp : rspOf st.data = rspOf u
  mem : ∀ q, Stk q → ¬ callStk u B q → ¬ Wn q → st.data.dmem.get? q = u.dmem.get? q
  mapped : ∀ q, Stk q → ¬ callStk u B q → (u.dmem.get? q).isSome → (st.data.dmem.get? q).isSome
  post : Q st.data

section
variable [Host] {k j : Nat} {b : BitVec 64} {n o : Nat} {pc' : Int64} {u st : MachineState}

omit [Host] in
theorem add_toNat_sub (b q : BitVec 64) : b + BitVec.ofNat 64 (q - b).toNat = q := by
  rw [show BitVec.ofNat 64 (q - b).toNat = q - b from BitVec.eq_of_toNat_eq (by simp)]
  bv_omega

omit [Host] in
theorem rsp_sub8 (x : BitVec 64) (B : Nat) :
    x - 8#64 - BitVec.ofNat 64 B = x - BitVec.ofNat 64 (B + 8) := by
  bv_omega

omit [Host] in
/-- The call's stack, from the callee's RSP (`x - 8`), is `callStk` at the site. -/
theorem scratchRet_callStk {m u : MachineData} {B : Nat}
    (hr : rspOf m = rspOf u - 8#64) {q : BitVec 64} : scratchRet m B q ↔ callStk u B q := by
  unfold scratchRet callStk
  rw [hr, rsp_sub8 _ _]

omit [Host] in
theorem scratch_callStk {m u : MachineData} {B : Nat}
    (hr : rspOf m = rspOf u - 8#64) {q : BitVec 64} (h : scratch m B q) : callStk u B q := by
  unfold scratch at h
  unfold callStk
  rw [hr, rsp_sub8 _ _] at h
  unfold InRange at *
  omega

/-- **A byte outside the return address's 8 is as at the site** after the call instruction. -/
theorem callEnd_get (hce : CallEnd k j b n o pc' u st) (ho : 8 ≤ o)
    (hsp : rspOf u.data = b + BitVec.ofNat 64 o) {q : BitVec 64} (hq : ¬ InRange (rspOf u.data - 8#64) 8 q) :
    st.data.dmem.get? q = u.data.dmem.get? q := by
  by_cases hin : InRange b n q
  · have hi : b + BitVec.ofNat 64 (q - b).toNat = q := add_toNat_sub b q
    rw [← hi]
    refine hce.2.2.2.2.2.2.1 _ hin ?_
    refine Classical.byContradiction fun hc ↦ hq ?_
    unfold InRange at *
    rw [hsp]
    bv_omega
  · exact hce.2.2.2.2.2.1 q hin

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}
  {L : PoolLayout} {i : Nat} {box tp dp p wp np : BitVec 64} {nl num : Nat}
  {k j : Nat} {b : BitVec 64} {n o : Nat} {rt : Runtime}

/-- The thread's stack. -/
abbrev StkOf (L : PoolLayout) (i : Nat) (q : BitVec 64) : Prop := InRange (L.stack i).1 (L.stack i).2 q

/-- What every library call site of the start has: the frame (`n` bytes at `b`, RSP `b + o`) and the call's stack
in the thread's stack, the call's stack mapped, RSP 16-aligned and the direction flag clear at the site. -/
structure SiteOk (L : PoolLayout) (i : Nat) (rt : Runtime) (b : BitVec 64) (n o : Nat) (u : MachineState) : Prop where
  o8 : 8 ≤ o
  on : o ≤ n
  noWrap : NoWrap b n
  rsp : rspOf u.data = b + BitVec.ofNat 64 o
  frame : ∀ q, InRange b n q → StkOf L i q
  budget : rt.budget + 8 ≤ (rspOf u.data).toNat
  stk : ∀ q, callStk u.data rt.budget q → StkOf L i q
  stkMapped : ∀ q, callStk u.data rt.budget q → (u.data.dmem.get? q).isSome
  align : (rspOf u.data).toNat % 16 = 0
  df : u.data.df = false

variable {u st : MachineState} {pc' : Int64}

omit [Host] in
theorem SiteOk.ret_stk (hs : SiteOk L i rt b n o u) {q : BitVec 64} (hq : InRange (rspOf u.data - 8#64) 8 q) :
    callStk u.data rt.budget q := by
  have := hs.budget
  unfold callStk InRange at *
  bv_omega

/-- At the callee's entry the call's stack is mapped, on any view that `R` relates to. -/
theorem SiteOk.view_stack
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o pc' u st) {d : DataMem} (hd : R st.data.dmem d)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    StackOk (view st d).data rt.budget ∧ (rspOf (view st d).data).toNat % 16 = 8 ∧
      ∀ q, scratchRet (view st d).data rt.budget q → StkOf L i q := by
  have hr : rspOf (view st d).data = rspOf u.data - 8#64 := hce.2.2.1
  have hB := hs.budget
  have hal := hs.align
  have hiff : ∀ q, scratchRet (view st d).data rt.budget q ↔ callStk u.data rt.budget q :=
    fun q ↦ scratchRet_callStk hr
  refine ⟨⟨?_, ?_, fun x hx ↦ ?_⟩, ?_, fun q hq ↦ hs.stk q ((hiff q).1 hq)⟩
  · rw [hr]; bv_omega
  · rw [hr]; bv_omega
  · have hq : callStk u.data rt.budget (rspOf (view st d).data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 x) :=
      (hiff _).1 (LibcWitness.inRange_ofNat hx (by omega))
    show (d.get? _).isSome
    rw [hy.keep _ _ hd _ (hKi.stk _ (hs.stk _ hq))]
    by_cases hin : InRange b n (rspOf (view st d).data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 x)
    · obtain ⟨y, hy, hey⟩ : ∃ y < n, b + BitVec.ofNat 64 y = rspOf (view st d).data - BitVec.ofNat 64 rt.budget +
          BitVec.ofNat 64 x := ⟨_, hin, add_toNat_sub _ _⟩
      rw [← hey]
      exact hce.2.2.2.2.2.2.2 y hy
    · rw [hce.2.2.2.2.2.1 _ hin]
      exact hs.stkMapped _ hq
  · rw [hr]; bv_omega

/-- The return address's 8 bytes on a view `R` relates to hold the return address. -/
theorem SiteOk.view_ret
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o pc' u st) {d : DataMem} (hd : R st.data.dmem d)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    retOf (view st d).data = Host.addrOf (k + (j + 1)) := by
  refine (ProverX64V3Clmul.Runtime.retOf_congr (m' := (view st d).data) (m := st.data) rfl fun x hx ↦ ?_).trans hce.2.1
  have hB := hs.budget
  have hq : InRange (rspOf u.data - 8#64) 8 (rspOf st.data + BitVec.ofNat 64 x) := by
    rw [hce.2.2.1]
    exact LibcWitness.inRange_ofNat hx (by omega)
  exact hy.keep _ _ hd _ (hKi.stk _ (hs.stk _ (hs.ret_stk hq)))

/-- **A byte of the thread's stack outside the call's stack is, on the view, as at the site.** -/
theorem SiteOk.view_get
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o pc' u st) {d : DataMem} (hd : R st.data.dmem d)
    {q : BitVec 64} (hq : StkOf L i q) (hc : ¬ callStk u.data rt.budget q)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) : d.get? q = u.data.dmem.get? q := by
  rw [hy.keep _ _ hd _ (hKi.stk _ hq)]
  exact callEnd_get hce hs.o8 hs.rsp fun h ↦ hc (hs.ret_stk h)

theorem SiteOk.view_isSome
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o pc' u st) {d : DataMem} (hd : R st.data.dmem d)
    {q : BitVec 64} (hq : StkOf L i q) (hu : (u.data.dmem.get? q).isSome)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) : (d.get? q).isSome := by
  by_cases hc : callStk u.data rt.budget q
  · rw [hy.keep _ _ hd _ (hKi.stk _ hq)]
    by_cases hin : InRange b n q
    · obtain ⟨y, hy, hey⟩ : ∃ y < n, b + BitVec.ofNat 64 y = q := ⟨_, hin, add_toNat_sub _ _⟩
      rw [← hey]
      exact hce.2.2.2.2.2.2.2 y hy
    · rw [hce.2.2.2.2.2.1 _ hin]
      exact hu
  · rw [hs.view_get hy hce hd hq hc hKi]
    exact hu

/-- **The premises of a `LibCallAt` contract at the state a call instruction reached**, on every view `R` relates
to and every library state of `Lg`: the library in order (`hok`), the call's stack mapped and the thread's, which no
library state owns (`hown`), the direction flag clear, RSP `8` modulo `16`, the named bytes none of the library's
(`hRWo`), and `Pre` (`hPre`). -/
theorem libPre_at {Rl Wl : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hok : ∀ g, Lg g → Call.ok g) (hown : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o pc' u st)
    (hRWo : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Rl g (view st d).data q ∨ Wl g (view st d).data q →
      ¬ Call.own g q)
    (hPre : ∀ g d, Lg g → R st.data.dmem d → Pre g (view st d).data)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    ∀ g d, Lg g → R st.data.dmem d → LibPre rt Call (Rl g) (Wl g) (Pre g) g (view st d).data := fun g d hg hd ↦ by
  obtain ⟨hsk, hal, hsc⟩ := hs.view_stack hy hce hd hKi
  exact ⟨hok g hg, hsk, hce.2.2.2.2.1.trans hs.df, hal,
    fun q hq ↦ hq.elim (fun h ↦ hown g q (hsc q h)) (hRWo g d hg hd q), hPre g d hg hd⟩

/-- **A call of the C library by its `LibCallAt` contract, at the state a call instruction reached** (`got_then`'s
and `plt_then`'s `hcall`): `stepAt_lib` with the contract's premises from the site (`SiteOk`) and the library in
order (`hok`). The call's stack is in the thread's stack, which no state of the library owns (`hown`, from
`OwnApart (ThreadsOwn L)`), and none of `F` (`hF`); its named bytes `Rl`, `Wl` are none of the library's either
(`hRWo`), the named writes within `Wn` as the site gives them, none of `F` and none of the library's. The contract's
`Pre` holds on every view (`hPre`). Its return is `LibBack`: the callee-saved registers kept,
the direction flag clear, and the guarantee `Post` from some library state of `Lg`, on data whose registers are the
site's but RSP. -/
theorem lib_at {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label} {Wn : BitVec 64 → Prop}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hl : lib (Kraken.label! l)) (hsys : Kraken.label! l ≠ Kraken.label! "syscall")
    (hcall : ∀ g (s : MachineState), Lg g → s.pc = Kraken.label! l →
      (∀ q, Call.wr tb g s q → libWr rt (Wl g) s.data q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g s Q → Call.call tb g s Q) ∧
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
    StepAt lib Call Spawn tb F R Lg st (LibBack k j rt.budget u.data (StkOf L i) Wn fun m' ↦
      (∀ r, calleeSaved r = true → reg m' r = reg u.data r) ∧ m'.df = false ∧
      (∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
      ∃ g g' m, Lg g ∧ (∀ r, r ≠ .rsp → reg m r = reg u.data r) ∧ Post g g' m m') := by
  have hpc : st.pc = Kraken.label! l := hce.1
  -- its writes: the call's stack and the named writes
  have hwr : ∀ g d, Lg g → R st.data.dmem d → ∀ q, libWr rt (Wl g) (view st d).data q →
      callStk u.data rt.budget q ∨ Wn q :=
    fun g d hg hd q hq ↦ by
      rcases hq with hq | hq
      · exact .inl (scratch_callStk (m := (view st d).data) hce.2.2.1 hq)
      · exact .inr (hWn g d hg hd q hq)
  refine stepAt_lib (Rl := Rl) (Wl := Wl) (Rel := Rel) (Pre := Pre) (Post := Post)
    (Wr := fun q ↦ callStk u.data rt.budget q ∨ Wn q)
    (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) (hpc ▸ hl) (hpc ▸ hsys) hpc
    (fun g d g' st' o _ _ ↦ hspw g _ g' st' o hpc)
    (fun g d hg hd ↦ have h := hcall g (view st d) hg hpc
      ⟨fun q hq ↦ hwr g d hg hd q (h.1 q hq), h.2.1, h.2.2⟩) (fun g d hg hd ↦ ?_)
    hwr (fun q _ ↦ Site.mem_allAddrs q) (fun q hq h ↦ h.elim (hF q hq) (hWnF q hq))
    (fun g hg q hq ↦ hq.elim (fun h ↦ hown g q (hs.stk q h)) (hWnO g hg q))
    (fun g d g' m' _ _ h ↦ hkeep g g' _ m' h)
    (fun g d g' st' hg hd hr ↦ ?_) hy.refl hy.lib
  · -- the contract's premises
    exact libPre_at hy hok hown hs hce hRWo hPre hKi g d hg hd
  · -- its return
    obtain ⟨hpc', hrsp, hso, ⟨hsv, hko⟩, -, hdf, hpost⟩ := hr
    have hB := hs.budget
    have hrv : rspOf (view st d).data = rspOf u.data - 8#64 := hce.2.2.1
    have hmap : ∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome := fun q hq hu ↦
      hko q (fun h ↦ h.elim (hown g' q hq) (hRel g _ q))
        (hs.view_isSome hy hce hd hq hu hKi)
    refine ⟨hpc'.trans (hs.view_ret hy hce hd hKi), by rw [hrsp, hrv]; bv_omega,
      fun q hq hc hw ↦ ?_, fun q hq _ hu ↦ hmap q hq hu, fun r hr ↦ ?_, hdf, hmap, g, g', (view st d).data, hg,
      fun r hr ↦ hce.2.2.2.1 r hr, hpost⟩
    · rw [hso q ?_]
      · exact hs.view_get hy hce hd hq hc hKi
      rintro ((hsc | hwl) | ho | ho)
      · exact hc (scratch_callStk hrv hsc)
      · exact hw (hWn g d hg hd q hwl)
      · exact hown g q hq ho
      · exact hown g' q hq ho
    · have hne : r ≠ .rsp := by rintro rfl; exact absurd hr (by decide)
      exact (hsv r hr).trans (hce.2.2.2.1 r hne)

/-- **A call of the C library by its `LibCallAt` contract guarantees `Post` on the run's states** (`lib_at`'s
contract, `Lift.step_lib_post`'s premise): at the state a call instruction reached, from every library state `g` of
`Lg` and every view `d` that `R` relates to, the call's returns meet `Post g` from the view's data. -/
theorem libCall_at {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hcall : ∀ g (s : MachineState), Lg g → s.pc = Kraken.label! l →
      (∀ q, Call.wr tb g s q → libWr rt (Wl g) s.data q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g s Q → Call.call tb g s Q) ∧
      (Call.call tb g s (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = s.data.fsBase ∧ ∀ Q, Call.call tb g s Q → Q g' st'))
    (hok : ∀ g, Lg g → Call.ok g) (hown : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o (Kraken.label! l) u st)
    (hRWo : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Rl g (view st d).data q ∨ Wl g (view st d).data q →
      ¬ Call.own g q)
    (hPre : ∀ g d, Lg g → R st.data.dmem d → Pre g (view st d).data)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    ∀ g d, Lg g → R st.data.dmem d →
      Call.call tb g (view st d) fun g' st' ↦ Post g g' (view st d).data st'.data := fun g d hg hd ↦
  (hcall g (view st d) hg hce.1).2.1 _
    (libCallAt_of hce.1 (libPre_at hy hok hown hs hce hRWo hPre hKi g d hg hd) fun _ _ hr ↦ hr.2.2.2.2.2.2)

/-- **A call of `__tls_get_addr` by `TlsCalls`, at the state a call instruction reached** (`plt_then`'s `hcall`):
`stepAt_tls` with its premises from the site (`SiteOk`), the library in order (`hok`) and the `tls_index` (the 16
bytes at the site's RDI) data memory on every view (`hidx`). Its writes are the call's stack, none of `F` (`hF`), and
the thread's `errno` word (`tb + off`), which is none of the library's (`hEo`) and none of `F` (`hEF`). It returns to
`LibBack`, RAX the thread's block `tb` plus the `tls_index`'s offset on the view. -/
theorem tls_at {off : BitVec 64} (hT : TlsCalls rt Call off)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hl : lib (Kraken.label! "__tls_get_addr"))
    (hsys : Kraken.label! "__tls_get_addr" ≠ Kraken.label! "syscall")
    (hspw : ∀ g (s : MachineState) g' st' o, s.pc = Kraken.label! "__tls_get_addr" → ¬ Spawn tb g s g' st' o)
    (hok : ∀ g, Lg g → Call.ok g) (hown : ∀ g q, StkOf L i q → ¬ Call.own g q)
    (hF : ∀ q, F q → ¬ callStk u.data rt.budget q)
    (hEo : ∀ g q, InRange (tb + off) 4 q → ¬ Call.own g q) (hEF : ∀ q, F q → ¬ InRange (tb + off) 4 q)
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o (Kraken.label! "__tls_get_addr") u st)
    (hidx : ∀ g d, Lg g → R st.data.dmem d → Mapped d (reg u.data .rdi) 16 ∧ NoWrap (reg u.data .rdi) 16)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    StepAt lib Call Spawn tb F R Lg st (LibBack k j rt.budget u.data (StkOf L i) (InRange (tb + off) 4) fun m' ↦
      (∀ r, calleeSaved r = true → reg m' r = reg u.data r) ∧ m'.df = false ∧
      (∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
      ∃ d, R st.data.dmem d ∧ reg m' .rax = tb + BitVec.ofNat 64 (wordOf d (reg u.data .rdi + 8#64) 8)) := by
  have hpc : st.pc = Kraken.label! "__tls_get_addr" := hce.1
  have hB := hs.budget
  have hrdi : reg st.data .rdi = reg u.data .rdi := hce.2.2.2.1 .rdi (by decide)
  refine stepAt_tls (Wr := fun q ↦ callStk u.data rt.budget q ∨ InRange (tb + off) 4 q)
    (wl := (List.range (2 ^ 64)).map (BitVec.ofNat 64)) hT (hpc ▸ hl)
    (hpc ▸ hsys) hpc (fun g d g' st' o _ _ ↦ hspw g _ g' st' o hpc) (fun g d hg hd ↦ ?_) (fun q hq ↦ ?_)
    (fun q _ ↦ Site.mem_allAddrs q) (fun q hq h ↦ h.elim (hF q hq) (hEF q hq))
    (fun g _ q hq ↦ hq.elim (fun h ↦ hown g q (hs.stk q h)) (hEo g q)) (fun g d st' hg hd hr ↦ ?_) hy.refl hy.lib
  · -- the contract's premises
    obtain ⟨hsk, hal, hsc⟩ := hs.view_stack hy hce hd hKi
    obtain ⟨hm, hnw⟩ := hidx g d hg hd
    refine ⟨hok g hg, hsk, hce.2.2.2.2.1.trans hs.df, hal, fun q hq ↦ hown g q (hsc q hq), ?_, ?_⟩
    · show Mapped d (reg st.data .rdi) 16
      rw [hrdi]; exact hm
    · show NoWrap (reg st.data .rdi) 16
      rw [hrdi]; exact hnw
  · exact hq.imp (scratch_callStk hce.2.2.1) id
  · obtain ⟨hpc', hrsp, hrax, hso, ⟨hsv, hko⟩, -, hdf⟩ := hr
    have hrv : rspOf (view st d).data = rspOf u.data - 8#64 := hce.2.2.1
    have hmap : ∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome := fun q hq hu ↦
      hko q (hown g q hq) (hs.view_isSome hy hce hd hq hu hKi)
    refine ⟨hpc'.trans (hs.view_ret hy hce hd hKi), by rw [hrsp, hrv]; bv_omega, fun q hq hc hw ↦ ?_,
      fun q hq _ hu ↦ hmap q hq hu, fun r hr ↦ ?_, hdf, hmap, d, hd, hrax.trans (by rw [← hrdi]; rfl)⟩
    · rw [hso q ?_]
      · exact hs.view_get hy hce hd hq hc hKi
      rintro ((hsc | he) | ho)
      · exact hc (scratch_callStk hrv hsc)
      · exact hw he
      · exact hown g q hq ho
    · have hne : r ≠ .rsp := by rintro rfl; exact absurd hr (by decide)
      exact (hsv r hr).trans (hce.2.2.2.1 r hne)

/-! ## The call instruction and the library's step, as one run from the site -/

/-- Every address, listed. -/
abbrev allAddrs : List (BitVec 64) := (List.range (2 ^ 64)).map (BitVec.ofNat 64)

variable {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A call through the GOT by its `LibCallAt` contract, from the site to its return** (`got_then` with `lib_at`):
the walk `hw` of the call instruction at directive `j` (frame `n` bytes at `b`, RSP 8 above its base), the GOT slot
holding the function's address and kept (`StartImage`). -/
theorem got_lib {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop} {l : Label} {Wn : BitVec 64 → Prop} {S' : SState}
    (hlib : TextOk lib)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hp : Placed code k) (hw : run code jt cuts j (cGot l n 8) = some [⟨[], S', .call l (j + 1)⟩])
    (hi : j ∉ cuts)
    (hc : CallLeaf S' 8) (hpc : u.pc = Host.addrOf (k + j)) (hs : SiteOk L i rt b n 8 u)
    (hf : Mapped u.data.dmem b n) (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hg : Mapped u.data.dmem (gotAddr l) 8) (hgn : NoWrap (gotAddr l) 8) (hap : Apart b n (gotAddr l) 8)
    (hK : ∀ q, InRange (gotAddr l) 8 q → Kp q)
    (hl : lib (Kraken.label! l)) (hsys : Kraken.label! l ≠ Kraken.label! "syscall")
    (hcall : ∀ g (s : MachineState), Lg g → s.pc = Kraken.label! l →
      (∀ q, Call.wr tb g s q → libWr rt (Wl g) s.data q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g s Q → Call.call tb g s Q) ∧
      (Call.call tb g s (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = s.data.fsBase ∧ ∀ Q, Call.call tb g s Q → Q g' st'))
    (hspw : ∀ g (s : MachineState) g' st' o, s.pc = Kraken.label! l → ¬ Spawn tb g s g' st' o)
    (hok : ∀ g, Lg g → Call.ok g) (hown : ∀ g q, StkOf L i q → ¬ Call.own g q) (hRel : ∀ g m q, ¬ Rel g m q)
    (hkeep : ∀ g g' m m', Post g g' m m' → ∀ q, Call.own g q → Call.own g' q) (hF : ∀ q, F q → ¬ StkOf L i q)
    (hDs : ∀ q, StkOf L i q → ¬ InRange (addrOf dtorsKeyLabel) 8 q)
    (hRWo : ∀ st, CallEnd k j b n 8 (Kraken.label! l) u st → ∀ g d, Lg g → R st.data.dmem d →
      ∀ q, Rl g (view st d).data q ∨ Wl g (view st d).data q → ¬ Call.own g q)
    (hWn : ∀ st, CallEnd k j b n 8 (Kraken.label! l) u st → ∀ g d, Lg g → R st.data.dmem d →
      ∀ q, Wl g (view st d).data q → Wn q)
    (hWnF : ∀ q, F q → ¬ Wn q) (hWnO : ∀ g, Lg g → ∀ q, Wn q → ¬ Call.own g q)
    (hPre : ∀ st, CallEnd k j b n 8 (Kraken.label! l) u st → ∀ g d, Lg g → R st.data.dmem d →
      Pre g (view st d).data)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Eventually (StepAt lib Call Spawn tb F R Lg) (LibBack k j rt.budget u.data (StkOf L i) Wn fun m' ↦
      (∀ r, calleeSaved r = true → reg m' r = reg u.data r) ∧ m'.df = false ∧
      (∀ q, StkOf L i q → (u.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧
      ∃ g g' m, Lg g ∧ (∀ r, r ≠ .rsp → reg m r = reg u.data r) ∧ Post g g' m m') u :=
    got_then (hi := hi) (hKi := hKi) hlib hy hp hw hc hs.o8 hpc hs.rsp hf hs.noWrap hslot hg hgn hap hs.frame
      (fun q h ↦ hDs q (hs.frame q h)) hK
    (wl := allAddrs) (fun q _ ↦ Site.mem_allAddrs q) (fun q hq h ↦ hF q hq (hs.frame q h)) fun st h ↦
    lib_at hy hl hsys hcall hspw hok hown hRel hkeep (fun q hq h ↦ hF q hq (hs.stk q h)) hs h (hRWo st h)
      (hWn st h) hWnF hWnO (hPre st h) hKi

/-! ## The contracts cut to a label (`got_lib`'s `hcall`) -/

/-- **A call of `StartCalls` at `l`** (one of `startLabels`), by the disjunct `hin` of `StartCallIn`
(`startIn_atexit`, `startIn_self`, `startIn_setname`, `startIn_setspecific`, `startIn_keyDelete`,
`startIn_keyCreate`), its named writes `Wl` holding `startW`'s. -/
theorem start_cut {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hS : StartCalls rt Call lib off B K) {l : Label}
    (hlm : l ∈ startLabels) {Rl Wl Rel : G → MachineData → BitVec 64 → Prop} {Pre : G → MachineData → Prop}
    {Post : G → G → MachineData → MachineData → Prop}
    (hWs : ∀ g m q, startW (tb + off) (Kraken.label! l) m q → Wl g m q)
    (hin : ∀ g st Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g st Q →
      StartCallIn rt Call lib off tb B K g st Q) :
    ∀ g (s : MachineState), Lg g → s.pc = Kraken.label! l →
      (∀ q, Call.wr tb g s q → libWr rt (Wl g) s.data q) ∧
      (∀ Q, LibCallAt rt Call l (Rl g) (Wl g) (Rel g) (Pre g) (Post g) g s Q → Call.call tb g s Q) ∧
      (Call.call tb g s (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = s.data.fsBase ∧ ∀ Q, Call.call tb g s Q → Q g' st') := fun g s _ hpc ↦
  have h := hS tb g s ⟨l, hlm, hpc⟩
  ⟨fun q hq ↦ by rw [h.2.1] at hq; rw [hpc] at hq; exact hq.imp id (hWs g _ q), fun Q hQ ↦ (h.2.2.1 Q).2 (hin g s Q hQ),
    h.2.2.2⟩

/-- **A call of `free`** by `AllocCalls A` (its entry none of the allocations'), the freed block's bytes its named
reads and writes. -/
theorem free_cut {A : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} (hAl : AllocCalls rt A Call off B K Img)
    (hne : ¬ AllocPc A (Kraken.label! A.free)) :
    ∀ g (s : MachineState), Lg g → s.pc = Kraken.label! A.free →
      (∀ q, Call.wr tb g s q → libWr rt (oldBlk B g) s.data q) ∧
      (∀ Q, LibCallAt rt Call A.free (oldBlk B g) (oldBlk B g) (fun _ _ ↦ False)
        (fun m ↦ reg m .rdi = 0 ∨ ∃ n, B g (reg m .rdi) n ∧ Mapped m.dmem (reg m .rdi) n ∧ NoWrap (reg m .rdi) n ∧
          ∀ i < n, ¬ scratchRet m rt.budget (reg m .rdi + BitVec.ofNat 64 i) ∧
            ¬ Call.own g (reg m .rdi + BitVec.ofNat 64 i))
        (fun g' m _ ↦ ((∀ p n, B g p n → ¬ p = reg m .rdi → B g' p n) ∧ ∀ n, K g n → K g' n) ∧
          (∀ q, Call.own g q → Call.own g' q) ∧ (reg m .rdi ≠ 0 → ∀ n, B g (reg m .rdi) n →
            (∀ n', ¬ B g' (reg m .rdi) n') ∧ ∀ i < n, Call.own g' (reg m .rdi + BitVec.ofNat 64 i)))
        g s Q → Call.call tb g s Q) ∧
      (Call.call tb g s (fun _ _ ↦ True) → ∃ g' st', st'.data.fsBase = s.data.fsBase ∧ ∀ Q, Call.call tb g s Q → Q g' st') := fun g s _ hpc ↦
  have h := hAl.2.2 tb g s (.inr hpc)
  ⟨fun q hq ↦ by
    rw [h.2.1] at hq
    refine hq.imp id fun h' ↦ ?_
    rcases h' with ⟨-, h'⟩ | ⟨hp, -⟩ | ⟨hp, -⟩
    · exact h'
    · exact absurd (.inr (.inr (.inr (hpc.symm.trans hp)))) hne
    · exact absurd (by rw [← hpc]; exact hp) hne, fun Q hQ ↦ (h.2.2.1 Q).2 (.inl hQ), h.2.2.2⟩

/-- **A library call reads atomically** when its reads are kept bytes (`StartHyp.keep`: memories that `R` relates
agree on them) and its writes outside the library's bytes are in `W` (`Atomic`'s clause (b), `StartNoRead`). -/
theorem atomAt_kept {K W' W : BitVec 64 → Prop} {s : MachineState} (hy : StartHyp Call Lg R tp K W')
    (hl : lib s.pc) (hrd : ∀ g d, Lg g → R s.data.dmem d → ∀ q, Call.rd tb g (view s d) q → K q)
    (hwr : ∀ g d, Lg g → R s.data.dmem d → ∀ q, Call.wr tb g (view s d) q → ¬ Call.own g q → W q) :
    Lift.AtomAt lib Call tb W K R Lg s := fun g d hg hd ↦
  have hr : ∀ q, Reads lib Call tb g s d q → K q := fun q hq ↦
    hq.elim (fun h ↦ hrd g d hg hd q h.2) fun h ↦ absurd hl h.1
  ⟨.inr fun q hq d₁ d₂ hR ↦ (hy.keep d₁ d₂ hR q (hr q hq)).symm, fun _ q hq ho ↦ hwr g d hg hd q hq ho, hr⟩

/-! ## What the start reads (`StartRd`) -/

/-- **A step that reads within `Rd ⊆ StartRd` reads within `StartRd`.** -/
theorem stepA_rd {W Rd : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (hRd : ∀ q, Rd q → StartRd L i box tp dp p wp np nl num q)
    (h : Lift.StepA lib Call Spawn tb F W Rd R Lg s P) :
    Lift.StepA lib Call Spawn tb F W (StartRd L i box tp dp p wp np nl num) R Lg s P :=
  ⟨h.1, Lift.AtomAt.mono (fun _ h ↦ h) hRd h.2⟩

/-- **A run whose steps read within `Rd ⊆ StartRd`** reads within `StartRd` (`stepA_rd` at each step). -/
theorem eventually_rd {W Rd : BitVec 64 → Prop} {s : MachineState} {Q : MachineState → Prop}
    (hRd : ∀ q, Rd q → StartRd L i box tp dp p wp np nl num q)
    (h : Eventually (Lift.StepA lib Call Spawn tb F W Rd R Lg) Q s) :
    Eventually (Lift.StepA lib Call Spawn tb F W (StartRd L i box tp dp p wp np nl num) R Lg) Q s :=
  Lift.eventually_rel (fun _ _ ↦ stepA_rd hRd) h

/-- The thread's stack is read within `StartRd`. -/
theorem stk_rd {q : BitVec 64} (h : StkOf L i q) : StartRd L i box tp dp p wp np nl num q := .inl (.inl h)

/-- **What a `StartCalls` entry reads** (`StartCalls`' `rd`): its stack and `startR`'s bytes. -/
theorem start_rd {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hS : StartCalls rt Call lib off B K) {g : G}
    {s : MachineState} (hpc : StartPc s.pc) : ∀ q, Call.rd tb g s q → libRd rt (startR s.pc) s.data q :=
  fun q hq ↦ by rw [(hS tb g s hpc).1] at hq; exact hq

/-- **What `free` reads** (`AllocCalls`' `rd`): its stack and the freed block. -/
theorem free_rd {A : AllocEntries} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} {off : BitVec 64} (hAl : AllocCalls rt A Call off B K Img) {g : G} {s : MachineState}
    (hpc : s.pc = Kraken.label! A.free) : ∀ q, Call.rd tb g s q → libRd rt (oldBlk B g) s.data q :=
  fun q hq ↦ by
    rw [(hAl.2.2 tb g s (.inr hpc)).1] at hq
    exact hq.imp id And.right

/-- **What `__tls_get_addr` reads** (`TlsCalls`' `rd`): its stack and the `tls_index`'s 16 bytes at RDI. -/
theorem tls_rd {off : BitVec 64} (hT : TlsCalls rt Call off) {g : G} {s : MachineState}
    (hpc : s.pc = Kraken.label! "__tls_get_addr") :
    ∀ q, Call.rd tb g s q → libRd rt (fun m ↦ InRange (reg m .rdi) 16) s.data q :=
  fun q hq ↦ by rw [(hT tb g s hpc).1] at hq; exact hq

/-- **A library call at a call site reads atomically, within `StartRd`** (`atomAt_kept`): it reads its stack (the
call's stack, in the thread's stack) and named bytes `Rn` that the others keep, and writes, outside the library's
bytes, its stack and named bytes `Wn`, all in `W`. -/
theorem site_atom {Rn Wn : G → MachineData → BitVec 64 → Prop} {W : BitVec 64 → Prop} {pc' : Int64}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o pc' u st) (hl : lib st.pc)
    (hrd : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Call.rd tb g (view st d) q → libRd rt (Rn g) (view st d).data q)
    (hwr : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Call.wr tb g (view st d) q → libWr rt (Wn g) (view st d).data q)
    (hRn : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Rn g (view st d).data q → Kp q)
    (hWn : ∀ g d, Lg g → R st.data.dmem d → ∀ q, Wn g (view st d).data q → W q) (hW : ∀ q, StkOf L i q → W q)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Lift.AtomAt lib Call tb W (StartRd L i box tp dp p wp np nl num) R Lg st :=
  Lift.AtomAt.mono (fun _ h ↦ h) (fun _ h ↦ .inl (hKi.sub _ h)) (atomAt_kept hy hl
    (fun g d hg hd q hq ↦ (hrd g d hg hd q hq).elim (fun h ↦ hKi.stk _ ((hs.view_stack hy hce hd hKi).2.2 q h))
      (hRn g d hg hd q))
    fun g d hg hd q hq _ ↦ (hwr g d hg hd q hq).elim (fun h ↦ hW q (hs.stk q (scratch_callStk hce.2.2.1 h)))
      (hWn g d hg hd q))

/-- **A `StartCalls` entry at a call site reads atomically, within `StartRd`**: `startR` (`pthread_setname_np`'s
name, in the thread's frame) kept, `startW` (`pthread_key_create`'s out word, the thread's `errno` word at
`tb + off`) in `W`. -/
theorem start_atom {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    (hS : StartCalls rt Call lib off B K)
    {W : BitVec 64 → Prop} {l : Label} (hlm : l ∈ startLabels)
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o (Kraken.label! l) u st) (hl : lib st.pc)
    (hRn : ∀ d, R st.data.dmem d → ∀ q, startR (Kraken.label! l) (view st d).data q → Kp q)
    (hWn : ∀ d, R st.data.dmem d → ∀ q, startW (tb + off) (Kraken.label! l) (view st d).data q → W q)
    (hW : ∀ q, StkOf L i q → W q) (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Lift.AtomAt lib Call tb W (StartRd L i box tp dp p wp np nl num) R Lg st := by
  have hpc : StartPc st.pc := ⟨l, hlm, hce.1⟩
  refine site_atom (Rn := fun _ ↦ startR (Kraken.label! l)) (Wn := fun _ ↦ startW (tb + off) (Kraken.label! l)) hy
    hs hce hl
    (fun g d _ _ q hq ↦ ?_) (fun g d _ _ q hq ↦ ?_) (fun _ d _ hd ↦ hRn d hd) (fun _ d _ hd ↦ hWn d hd) hW hKi
  · have h := start_rd hS (g := g) (s := view st d) hpc q hq
    rw [show (view st d).pc = Kraken.label! l from hce.1] at h
    exact h
  · have h := (hS tb g (view st d) hpc).2.1
    rw [h, show (view st d).pc = Kraken.label! l from hce.1] at hq
    exact hq

/-- **`free` at a call site reads atomically, within `StartRd`**: the freed block kept and in `W` (the box's). -/
theorem free_atom {A : AllocEntries} {off : BitVec 64} {B : G → BitVec 64 → Nat → Prop} {K : G → Nat → Prop}
    {Img : BitVec 64 → Prop} (hAl : AllocCalls rt A Call off B K Img)
    (hne : ¬ AllocPc A (Kraken.label! A.free)) {W : BitVec 64 → Prop}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o (Kraken.label! A.free) u st) (hl : lib st.pc)
    (hblk : ∀ g d, Lg g → R st.data.dmem d → ∀ q, oldBlk B g (view st d).data q → Kp q ∧ W q)
    (hW : ∀ q, StkOf L i q → W q) (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Lift.AtomAt lib Call tb W (StartRd L i box tp dp p wp np nl num) R Lg st :=
  site_atom (Rn := oldBlk B) (Wn := oldBlk B) hy hs hce hl
    (fun _ d _ _ q hq ↦ free_rd hAl (s := view st d) hce.1 q hq)
    (fun g d hg _ q hq ↦ (free_cut (Lg := Lg) hAl hne g (view st d) hg hce.1).1 q hq)
    (fun g d hg hd q hq ↦ (hblk g d hg hd q hq).1) (fun g d hg hd q hq ↦ (hblk g d hg hd q hq).2) hW hKi

/-- **`__tls_get_addr` at a call site reads atomically, within `StartRd`**: the `tls_index` at RDI kept (the image's,
`StartImage`). It writes, of the caller's, its stack and the thread's `errno` word at `tb + off` (in `W`). -/
theorem tls_atom {off : BitVec 64} (hT : TlsCalls rt Call off) {W : BitVec 64 → Prop}
    {Kp : BitVec 64 → Prop} (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hs : SiteOk L i rt b n o u) (hce : CallEnd k j b n o (Kraken.label! "__tls_get_addr") u st)
    (hl : lib st.pc) (hidx : ∀ q, InRange (reg u.data .rdi) 16 q → Kp q)
    (hE : ∀ q, InRange (tb + off) 4 q → W q) (hW : ∀ q, StkOf L i q → W q)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    Lift.AtomAt lib Call tb W (StartRd L i box tp dp p wp np nl num) R Lg st :=
  site_atom (Rn := fun _ m ↦ InRange (reg m .rdi) 16) (Wn := fun _ _ ↦ InRange (tb + off) 4) hy hs hce hl
    (fun _ d _ _ q hq ↦ tls_rd hT (s := view st d) hce.1 q hq)
    (fun g d _ _ q hq ↦ by rw [(hT tb g (view st d) hce.1).2.1] at hq; exact hq)
    (fun g d _ _ q hq ↦ hidx q (by rwa [show reg (view st d).data .rdi = reg u.data .rdi from
      hce.2.2.2.1 .rdi (by decide)] at hq))
    (fun _ _ _ _ q h ↦ hE q h) hW hKi

/-- The key argument (EDI) at the callee's entry, on any view, is the site's. -/
theorem callEnd_key {k j : Nat} {b : BitVec 64} {n o : Nat} {pc' : Int64} (hce : CallEnd k j b n o pc' u st)
    (d : DataMem) : keyOf (view st d).data = keyOf u.data := by
  unfold keyOf
  rw [show reg (view st d).data .rdi = reg u.data .rdi from hce.2.2.2.1 .rdi (by decide)]

end

end ProverAsm.Threads.Start
