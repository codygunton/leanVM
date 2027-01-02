import ProverX64V3Clmul.Runtime.Threads.Start.Stage8

/-!
# The start's thirteenth and fourteenth stages: `pthread_self` and `pthread_setname_np` (threads, a thread's start)

`tcall_upto` is a call of the C library through its GOT slot at `thread_start`'s frame, from the call instruction to
the view the call returned to (as `adv_at87` takes `pthread_setspecific`): the call instruction (`got_callOk`, a step
on the frame reading the slot), the library's step (given by the caller at every state the call instruction reaches,
`lib_at` with `start_cut` and `start_atom`), taken alone by `call_upto`. Its two parts are shared with the TLS call
through the stub (`Start/Stage14.lean`): `frun_upto` carries the count and `DTORS` across a run on the frame (the call
instruction, `tgot_upto`), and `lcall_upto` takes the library's step from the callee's entry. After it:

- the kept bytes off the stack and off the `errno` word are on the view as at the call;
- the thread's stack outside the call's stack is on the view as at the call (`LibBack`);
- the start's stack, `DTORS` and the count are mapped, the count as it was and `DTORS` still set.

`adv_at53`: at `pthread_self`'s call (53, `StartAt.at53`, stage `12`) the thread calls it and `setn_run` brings it to
`pthread_setname_np`'s call (56, `StartAt.at56`, stage `13`), RSI the name's copy at `sp - 72` whose last byte is `0`.
`adv_at56`: it calls `pthread_setname_np`, whose contract asks for a `NUL` within the 16 bytes at RSI, and `named_run`
brings it to the box's load (58, `StartAt.at58`, stage `14`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop}

/-- The bytes a library call of `thread_start` keeps, from the site `u`: `F`, and those off the call's stack, off the
thread's `errno` word and off its named writes in the frame `Wn`. -/
abbrev callF (F : BitVec 64 → Prop) (L : PoolLayout) (i : Nat) (rt : Runtime) (u : MachineData)
    (Wn : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  F q ∨ (¬ callStk u rt.budget q ∧ ¬ InRange ((L.tb i) + L.errnoOff) 4 q ∧ ¬ Wn q)

/-- The bytes a library call of the start writes that no other thread reads (`StartNoRead`). -/
abbrev callW (L : PoolLayout) (i : Nat) (box : BitVec 64) (q : BitVec 64) : Prop :=
  StkOf L i q ∨ InRange box 24 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q

/-- **A run on a frame in the start's stack region, up to `M`** (`spos_keep`): from the state `s1` at a position
at `m1`, a run of the start's steps that keeps every byte outside the frame (the `len` bytes at `b`) and writes none
that the others read: the start runs at `M`, or at `m2` it stands at the run's end (`Q`), the count its `v`
references plus the others', and `DTORS` still set if it was set at `m1`; thread `i` stood at states of `Inv` from
`m1` up to `m2`, and its steps kept `DTORS`' bytes (`DKept`). -/
theorem frun_upto_st (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    {b : BitVec 64} {len : Nat}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hfr : ∀ q, InRange b len q → StackReg rt sp q)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {Q : MachineState → Prop} {s1 : MachineState} {m1 : Nat}
    (hrun : Eventually (StepP lib Call Spawn tb (fun q ↦ F q ∨ ¬ InRange b len q) (fun _ ↦ False)
      (StartRd L i box tp dp p wp np nl num) R Lg (StartPlace lib) Inv) Q s1)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ Q s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m1 ≤ j → j < m2 → StandsAt r i Inv j) ∧ DKept r i m1 m2 := by
  rcases spos_keep hsys hsp r i n hy.trans hG (F₂ := fun q ↦ F q ∨ ¬ InRange b len q)
      (fun _ h ↦ .inl h) hy.keep (fun g hg q hq ↦ hy.not_own hg hq) hrun hp1 hm1M Lift.noReadOn_none with
    hrun | ⟨m2, s2, hm2, hm2M, hQ, hp2, hq2, -, hst2⟩
  · exact .inl hrun
  have hdF : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → F q ∨ ¬ InRange b len q := fun q hq ↦
    .inr fun hf ↦ hap q (off_dtors hq) (hfr q hf)
  have hcd := carry_upto hy hG hcnt hown
    (fun q hq ↦ .inr fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf)) hdF hp1 hm2 hm2M hp2 hq2 hst2 hc1
  exact .inr ⟨m2, s2, hm2, hm2M, hQ, hp2, hcd.1, hcd.2, hst2, dkept_of hy hG hdF hp1.1.1.1 hm2M hq2 hst2⟩

/-- **A run on a frame in the start's stack region, up to `M`** (`frun_upto_st` without the states). -/
theorem frun_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    {b : BitVec 64} {len : Nat}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hfr : ∀ q, InRange b len q → StackReg rt sp q)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {Q : MachineState → Prop} {s1 : MachineState} {m1 : Nat}
    (hrun : Eventually (StepP lib Call Spawn tb (fun q ↦ F q ∨ ¬ InRange b len q) (fun _ ↦ False)
      (StartRd L i box tp dp p wp np nl num) R Lg (StartPlace lib) Inv) Q s1)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ Q s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :=
  (frun_upto_st hsys hsp hy hap hfr hG hcnt hown hrun hp1 hm1M hc1).imp_right
    fun ⟨m2, s2, h1, h2, h3, h4, h5, h6, _, _⟩ ↦ ⟨m2, s2, h1, h2, h3, h4, h5, h6⟩

/-- **A call instruction through the GOT at a frame of the start, up to `M`** (`got_callOk` by `frun_upto`): at
directive `j` of `code` placed at `k` (each directive not a cut a place of `Ok₀`, one of the start's places and a
state of the guard there), the call of `l` (one of `threadSyms` or `startRtSyms`), from the state `s1` at a position
at `m1`, the frame the `nF` bytes at `b` in the start's stack region, RSP `b + oF`: the start runs at `M`, or at `m2`
it stands at `l`'s label (`CallEnd`), the count its `v` references plus the others', `DTORS` still set if it was;
thread `i` stood at states of `Inv` from `m1` up to `m2`, and its steps kept `DTORS`' bytes (`DKept`). -/
theorem got_upto_st (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k j : Nat} (hpl : Placed code k)
    {Ok₀ : Int64 → Prop} (hok : ∀ j, j ∉ cuts → j < code.length → Ok₀ (Host.addrOf (k + j)))
    (hcode : ∀ pc, Ok₀ pc → CodePc pc) (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {b : BitVec 64} {nF oF : Nat} (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF)
    {l : Label} {S' : Sym.SState}
    (hw : Sym.run code jt cuts j (cGot l nF oF) = some [⟨[], S', .call l (j + 1)⟩])
    (hcl : CallLeaf S' oF) (ho8 : 8 ≤ oF) (hon : oF ≤ nF) (hj : j ∉ cuts)
    (hls : l ∈ threadSyms ++ startRtSyms)
    {s1 : MachineState} {m1 : Nat} (hpc : s1.pc = Host.addrOf (k + j))
    (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF) (hmf : Mapped s1.data.dmem b nF)
    (himg : ThreadImage s1.data.dmem)
    (hrt : ∀ l ∈ startRtSyms, WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1))
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ CallEnd k j b nF oF (Kraken.label! l) s1 s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        (∀ j, m1 ≤ j → j < m2 → StandsAt r i Inv j) ∧ DKept r i m1 m2 := by
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange b nF q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  have hgI : ∀ q, InRange (gotAddr l) 8 q → StartImage q := fun q hq ↦
    (List.mem_append.1 hls).elim (fun h ↦ .inl ⟨_, h, hq⟩) fun h ↦ .inr (.inl ⟨_, h, hq⟩)
  have hslot : WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat :=
    (List.mem_append.1 hls).elim (himg.1 _) (hrt _)
  have hgn := hgnw _ hls
  have hgK : ∀ q, InRange (gotAddr l) 8 q → KO L i box tp dp p wp np nl num q := fun q hq ↦
    ko_img ((List.mem_append.1 hls).elim (fun h ↦ .inl ⟨_, h, hq⟩) fun h ↦ .inr (.inl ⟨_, h, hq⟩))
  have hn0 : 0 < nF := by omega
  have hapG : Apart b nF (gotAddr l) 8 :=
    apart_of_not (by decide) hn0 fun j hj ↦ hoffF _ (hgK _ (inRange_ofNat hj (by decide)))
  have hwc := got_callOk (Ok := Ok₀) hpl hw hcl ho8 hpc hrsp hmf hnwf hslot hslot.1 hgn hapG hok hj
  have hKf : ∀ q, InRange b nF q → Kp q := fun q hq ↦ hKi.stk q (hstk q (hfr q hq))
  exact frun_upto_st hsys hsp hy hap hfr hG hcnt hown
    (Lift.eventually_rel (fun _ _ h ↦ h.mono (fun _ h ↦ h) (fun _ h ↦ h)
        (fun q h ↦ .inl (hKi.sub q (h.elim (hKf q) fun h ↦ hKi.img q (hgI q h)))) (fun _ h ↦ h))
      (eventually_stepP_ok (W' := fun _ ↦ False) (wl := allAddrs) (Ok := StartPlace lib) hlib hy
        (fun q hq ↦ hq.elim (fun h ↦ h.elim (hKf q) fun h ↦ hKi.img q (hgI q h)) (hKf q))
        (fun q hq ↦ .inl (hstk q (hfr q hq)))
        (DtorsWhole.apart fun q hq hd ↦ hap q (off_dtors hd) (hfr q hq)) (fun q _ ↦ Site.mem_allAddrs q)
        (fun q hq hin ↦ hq.elim (fun hF ↦ hFW q (.inl (hstk q (hfr q hin))) hF) (· hin))
        (fun _ h ↦ .inr (.inl (hcode _ h))) hinv hwc))
    hp1 hm1M hc1

/-- **A call instruction through the GOT at a frame of the start, up to `M`** (`got_upto_st` without the
states). -/
theorem got_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k j : Nat} (hpl : Placed code k)
    {Ok₀ : Int64 → Prop} (hok : ∀ j, j ∉ cuts → j < code.length → Ok₀ (Host.addrOf (k + j)))
    (hcode : ∀ pc, Ok₀ pc → CodePc pc) (hinv : ∀ s, Ok₀ s.pc → Inv s)
    {b : BitVec 64} {nF oF : Nat} (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF)
    {l : Label} {S' : Sym.SState}
    (hw : Sym.run code jt cuts j (cGot l nF oF) = some [⟨[], S', .call l (j + 1)⟩])
    (hcl : CallLeaf S' oF) (ho8 : 8 ≤ oF) (hon : oF ≤ nF) (hj : j ∉ cuts)
    (hls : l ∈ threadSyms ++ startRtSyms)
    {s1 : MachineState} {m1 : Nat} (hpc : s1.pc = Host.addrOf (k + j))
    (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF) (hmf : Mapped s1.data.dmem b nF)
    (himg : ThreadImage s1.data.dmem)
    (hrt : ∀ l ∈ startRtSyms, WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ CallEnd k j b nF oF (Kraken.label! l) s1 s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        (¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :=
  (got_upto_st hsys hsp hlib hy hFW hstk hap hG hcnt hown hpl hok hcode hinv hfr hnwf hw hcl ho8 hon hj hls hpc
    hrsp hmf himg hrt hgnw hp1 hm1M hc1).imp_right
    fun ⟨m2, s2, h1, h2, h3, h4, h5, h6, _, _⟩ ↦ ⟨m2, s2, h1, h2, h3, h4, h5, h6⟩

/-- **A call instruction through the GOT at `thread_start`'s frame, up to `M`** (`got_upto_st` at `thread_start`'s
directives before the box's free, off the library's places): at `j`, the call of `l` (one of `threadSyms` or
`startRtSyms`), from the state `s1` at a position at `m1`: the start runs at `M`, or at `m2` it stands at `l`'s label
(`CallEnd`), the count its `v` references plus the others', `DTORS` still set; thread `i` stood at states of `Inv` off
the library's places from `m1` up to `m2`, and its steps kept `DTORS`' bytes (`DKept`). -/
theorem tgot_upto_st (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k) {l : Label} {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.ThreadStart.code ProverX64V3Clmul.Runtime.ThreadStart.jumpTargets
      ((j + 1) :: ThreadStart.tOff) j (cGot l 88 8) = some [⟨[], S', .call l (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ (j + 1) :: ThreadStart.tOff) (hls : l ∈ threadSyms ++ startRtSyms)
    {s1 : MachineState} {m1 : Nat} (hT : ThreadStart.TAt k (sp - 80#64) j s1)
    (hstack : StartStack s1.data.dmem rt sp) (himg : ThreadImage s1.data.dmem)
    (hrt : ∀ l ∈ startRtSyms, WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1))
    (hd1 : ¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ CallEnd k j (sp - 80#64) 88 8 (Kraken.label! l) s1 s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 ∧
        (∀ j, m1 ≤ j → j < m2 → StandsAt r i (fun s ↦ Inv s ∧ ¬ lib s.pc) j) ∧ DKept r i m1 m2 := by
  obtain ⟨hfr, -, hnwf⟩ := tFrame hstack
  exact (got_upto_st hsys hsp hlib hy hFW hstk hap hG.prog hcnt hown hpl (ThreadStart.tsOk hpl) (fun _ h ↦ h.code)
    (fun s h ↦ ⟨hI.code s h, h.not_lib hlib⟩) hfr hnwf hw hcl (Nat.le_refl _) (by decide) hj hls hT.pc hT.rsp
    hT.mapped himg hrt hgnw hp1 hm1M hc1).imp_right
    fun ⟨m2, s2, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨m2, s2, h1, h2, h3, h4, h5, h6 hd1, h7, h8⟩

/-- **A call instruction through the GOT at `thread_start`'s frame, up to `M`** (`tgot_upto_st` without the
states). -/
theorem tgot_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {tb sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i tb box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k) {l : Label} {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.ThreadStart.code ProverX64V3Clmul.Runtime.ThreadStart.jumpTargets
      ((j + 1) :: ThreadStart.tOff) j (cGot l 88 8) = some [⟨[], S', .call l (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ (j + 1) :: ThreadStart.tOff) (hls : l ∈ threadSyms ++ startRtSyms)
    {s1 : MachineState} {m1 : Nat} (hT : ThreadStart.TAt k (sp - 80#64) j s1)
    (hstack : StartStack s1.data.dmem rt sp) (himg : ThreadImage s1.data.dmem)
    (hrt : ∀ l ∈ startRtSyms, WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8)
    (hp1 : SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M) {v : Nat}
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (v + o m1))
    (hd1 : ¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m2 s2, m1 ≤ m2 ∧ m2 ≤ M ∧ CallEnd k j (sp - 80#64) 88 8 (Kraken.label! l) s1 s2 ∧
        SPos r i n tb F (StartRd L i box tp dp p wp np nl num) R s2 m2 ∧
        WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2) ∧
        ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 :=
  (tgot_upto_st hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpl hw hcl hj hls hT hstack himg hrt hgnw hp1 hm1M hc1
    hd1).imp_right fun ⟨m2, s2, h1, h2, h3, h4, h5, h6, _, _⟩ ↦ ⟨m2, s2, h1, h2, h3, h4, h5, h6⟩

omit [Host] in
/-- **A call site of the start before the box's free**: the frame (`nF` bytes at `b`, RSP `b + oF`) in the start's
stack region, RSP `e` bytes below `sp` (8 modulo 16, as `sp`), the call's stack mapped, DF clear. -/
theorem siteOk_of {L : PoolLayout} {i : Nat} {rt : Runtime} {sp b : BitVec 64} {nF oF e : Nat} {s1 : MachineState}
    (hstk : StartStackIn L i rt sp) (hstack : StartStack s1.data.dmem rt sp)
    (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF) (ho8 : 8 ≤ oF) (hon : oF ≤ nF)
    (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF) (hdeep : rspOf s1.data = sp - BitVec.ofNat 64 e)
    (he : e + 8 ≤ startFrames) (hal : e % 16 = 8) (hdf : s1.data.df = false) : SiteOk L i rt b nF oF s1 := by
  have hnw := hstack.noWrap
  unfold NoWrap at hnw
  exact
    { o8 := ho8
      on := hon
      noWrap := hnwf
      rsp := hrsp
      frame := fun q hq ↦ hstk q (hfr q hq)
      budget := by
        rw [hdeep]; unfold startDepth startFrames at *; bv_omega
      stk := fun q hq ↦ hstk q (callStk_regE hstack he hdeep hq)
      stkMapped := fun q hq ↦ by
        obtain ⟨he', hlt⟩ := eq_add_of_inRange (callStk_regE hstack he hdeep hq)
        rw [he']; exact hstack.mapped _ hlt
      align := by
        rw [hdeep]; have := hstack.align; unfold startDepth startFrames at *; bv_omega
      df := hdf }

/-- **A library call at a frame of the start, for the bytes `Kp` the others keep over its span, from the callee's
entry to the view after its return.** At `s2`, the entry of `l` (a state of the guard's `Inv`) that the call
instruction at `j` of the code placed at `k` reached from the site `s1` (`CallEnd`, the frame the `nF` bytes at `b`,
RSP `b + oF`, `e` bytes below `sp`), at a position at `m2`, the library's step given (`hstep`, with library states
where `Kx` holds from `m2` on, its named writes `Wn` in the start's stack or the thread's `errno` word, its return `Qp`
keeping the callee-saved registers, the direction flag clear and the stack mapped): the start runs at `M`, or at
`m3 + 1` it stands on its view at `j + 1`, where the bytes of `Kp` off the stack and the `errno` word, and the stack's
bytes outside the call's stack and `Wn`, are as at `s1`, the stack, the count and `DTORS` mapped, the count as at `m2`
and `DTORS` still set if it was set at `m2`. The call's contract may ask `Lw` of the library's state where it starts
(`call_upto_w`: a live key, `hw` while the thread waits at the call); the thread stood at the call, a state of `Inv`,
from `m2` to `m3`, its step kept `DTORS`' bytes (`DKept`), not stepping before its step at `m3`, and a guarantee `Q` of
the call's contract holds of the run's
library states around it and of the thread's state after it, which is `s3` on the view. A call whose contract may
also end the process gives its step the ends `LibBack ∨ Fat` (`lcall_upto_k` is the case `Fat := False`): at an end
of `Fat` the thread stands at `m3 + 1` on its view at `s3`, the view's stack bytes `s3`'s. -/
theorem lcall_upto_kf (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hstk : StartStackIn L i rt sp) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} {l : Label} (hl : lib (Kraken.label! l))
    {b : BitVec 64} {nF oF e : Nat} (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF)
    (ho8 : 8 ≤ oF) (hon : oF ≤ nF) (he2 : e + 8 ≤ startFrames) (hal : e % 16 = 8)
    {s1 : MachineState} (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF)
    (hdeep : rspOf s1.data = sp - BitVec.ofNat 64 e)
    (hstack : StartStack s1.data.dmem rt sp) (hdf : s1.data.df = false)
    (hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8)
    {s2 : MachineState} {m2 : Nat} (hce : CallEnd k j b nF oF (Kraken.label! l) s1 s2) (hinv2 : Inv s2)
    (hp2 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s2 m2) (hm2M : m2 ≤ M) {v : Nat}
    (hc2 : WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2))
    {Kx : G → Prop} (hKx : ∀ k', m2 ≤ k' → k' ≤ M → Kx (r.s k').lib)
    {Wn : BitVec 64 → Prop} (hWn : ∀ q, Wn q → StackReg rt sp q ∨ InRange ((L.tb i) + L.errnoOff) 4 q)
    {Qp : MachineData → Prop}
    (hQp : ∀ m', Qp m' → (∀ r, calleeSaved r = true → reg m' r = reg s1.data r) ∧ m'.df = false ∧
      ∀ q, StkOf L i q → (s1.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    {Lw : G → Prop} {Fat : MachineState → Prop}
    (hstep : SiteOk L i rt b nF oF s1 →
      Lift.StepAt lib Call Spawn (L.tb i) (callF F L i rt s1.data Wn) R (fun g ↦ (Lg g ∧ Kx g) ∧ Lw g) s2
        (fun s ↦ LibBack k j rt.budget s1.data (StkOf L i) Wn Qp s ∨ Fat s) ∧
      Lift.AtomAt lib Call (L.tb i) (callW L i box) (StartRd L i box tp dp p wp np nl num) R
        (fun g ↦ Lg g ∧ Kx g) s2)
    (hw : ∀ k', m2 ≤ k' → k' ≤ M → (∀ j', m2 ≤ j' → j' < k' → ¬ Lift.IS r i j') → Lw (r.s k').lib)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      (∃ m3 s3, m2 ≤ m3 ∧ m3 < M ∧ Fat s3 ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R
          (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) (m3 + 1) ∧
        ∀ q, StkOf L i q → ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s3.data.dmem.get? q) ∨
      ∃ m3 s3, m2 ≤ m3 ∧ m3 < M ∧ LibBack k j rt.budget s1.data (StkOf L i) Wn Qp s3 ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R
          (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) (m3 + 1) ∧
        (∀ q, Kp q → StartOff L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        (∀ q, StkOf L i q → ¬ callStk s1.data rt.budget q → ¬ Wn q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
          (startDepth rt + 8) ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (v + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ∧
        (∀ j', m2 ≤ j' → j' ≤ m3 → StandsAt r i Inv j') ∧ DKept r i m2 (m3 + 1) ∧
        (∀ j', m2 ≤ j' → j' < m3 → ¬ Lift.IS r i j') ∧
        Lift.IS r i m3 ∧ ∀ Q : G → G → MachineState → Prop,
          (∀ g d, (Lg g ∧ Kx g) → Lw g → R s2.data.dmem d → Call.call (L.tb i) g (view s2 d) (Q g)) →
          ∃ l, Q (r.s m3).lib (r.s (m3 + 1)).lib l ∧
            view l ((r.s (m3 + 1)).view (arch lib Call Spawn) i) =
              view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i) ∧
            ∀ q, ¬ Call.own (r.s (m3 + 1)).lib q →
              ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = l.data.dmem.get? q := by
  have hnw := hstack.noWrap
  unfold NoWrap at hnw
  have hcs : ∀ q, callStk s1.data rt.budget q → StackReg rt sp q := fun q hq ↦ callStk_regE hstack he2 hdeep hq
  have hoffF : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange b nF q := fun q hq hf ↦
    hap q hq.2 (hfr q hf)
  -- the site
  have hsite : SiteOk L i rt b nF oF s1 :=
    siteOk_of hstk hstack hfr hnwf ho8 hon hrsp hdeep he2 hal hdf
  -- the library's step, at its entry (RSP `e + 8` below `sp`): a state of the guard
  have hl2 : lib s2.pc := hce.1 ▸ hl
  have hF₂ : ∀ q, F q → callF F L i rt s1.data Wn q := fun _ h ↦ .inl h
  rcases call_upto_w (Lg := fun g ↦ Lg g ∧ Kx g) (Lw := Lw) hsys hsp r i n hy.trans hF₂ hy.keep
      (fun g hg q hq ↦ hy.not_own hg.1 hq) (hstep hsite).1 (hstep hsite).2 (place_lib hl2) hinv2
      (fun _ g hg d₁ d₂ d₃ ↦ hy.lib g d₁ d₂ d₃ hg.1)
      hp2 hm2M ((hG.mono hp2.1.1.1 (Nat.le_refl _)).and fun k' hk hkM ↦ hKx k' hk hkM)
      (hnr.mono hp2.1.1.1 (Nat.le_refl _)) hw with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hq3, hK3, hmp3, hst3, hno3, hIS3, hlp3⟩
  · exact .inl hrun
  rcases hback with hback | hfat
  swap
  · -- the process ended: the thread stands at the end, the stack kept on its view
    have hp3v := SPos.toView hy.refl hp3
    obtain ⟨⟨⟨-, -, -, -, -, -, -, hR3⟩, -, -⟩, -⟩ := hp3
    exact .inr (.inl ⟨m3, s3, by omega, hm3M, hfat, hp3v, fun q hq ↦ hy.keep _ _ hR3 q (hKi.stk q hq)⟩)
  have hnm2 : n ≤ m2 := hp2.1.1.1
  have hq3n := hp3.1.1.2.1
  have hp3v := SPos.toView hy.refl hp3
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR2⟩, -, -⟩, -⟩ := hp2
  obtain ⟨⟨⟨-, -, -, -, -, -, -, hR3⟩, -, -⟩, -⟩ := hp3
  have hoffE : ∀ q, KO L i box tp dp p wp np nl num q → ¬ callStk s1.data rt.budget q := fun q hq hc ↦
    hap q hq.2 (hcs q hc)
  have hoff3 : ∀ q, Kp q → StartOff L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
      ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q := fun q hK hO he ↦ by
    have hq : KO L i box tp dp p wp np nl num q := ⟨hKi.sub q hK, hO⟩
    rw [hK3 q hK (.inr ⟨hoffE q hq, he, fun hw ↦ (hWn q hw).elim (hap q hO) he⟩), hy.keep _ _ hR2 q hK,
      hce.2.2.2.2.2.1 q (hoffF q hq)]
  have hstk3 : ∀ q, StkOf L i q → ¬ callStk s1.data rt.budget q → ¬ Wn q →
      ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q := fun q hq hc hwn ↦ by
    rw [hy.keep _ _ hR3 q (hKi.stk q hq)]
    exact hback.mem q hq hc hwn
  have hmap3 : Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
      (startDepth rt + 8) := fun j hj ↦ by
    have hq := inRange_ofNat (a := sp - BitVec.ofNat 64 (startDepth rt)) hj (by omega)
    rw [hy.keep _ _ hR3 _ (hKi.stk _ (hstk _ hq))]
    exact (hQp _ hback.post).2.2 _ (hstk _ hq) (hstack.mapped j hj)
  have hc3 : WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (v + o (m3 + 1)) := by
    have h := count_keep r i n hcnt (F₂ := callF F L i rt s1.data Wn)
      (fun q hq ↦ .inr ⟨fun hc ↦ hap q (off_tp (in_wide hq (by decide))) (hcs q hc),
        fun he ↦ (errno_pairs hwa).2.2 q he (in_wide hq (by decide)),
        fun hw ↦ (hWn q hw).elim (hap q (off_tp (in_wide hq (by decide))))
          fun he ↦ (errno_pairs hwa).2.2 q he (in_wide hq (by decide))⟩) hown hnm2 v hc2 (m3 + 1 - m2)
      (by omega)
    rw [show m2 + (m3 + 1 - m2) = m3 + 1 by omega] at h
    exact h hq3n hq3
  have hdF : ∀ q, InRange (addrOf dtorsKeyLabel) 8 q → callF F L i rt s1.data Wn q := fun q hq ↦
    .inr ⟨fun hc ↦ hap _ (off_dtors hq) (hcs q hc), (dtors_apart hwa).2.1 _ hq,
      fun hw ↦ (hWn q hw).elim (hap _ (off_dtors hq)) ((dtors_apart hwa).2.1 _ hq)⟩
  have hd3 : ¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
      ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 := fun hd2 ↦ by
    have h := dtors_keep r i n hy hG (F₂ := callF F L i rt s1.data Wn) hdF hnm2 hd2 (m3 + 1 - m2) (by omega)
    rw [show m2 + (m3 + 1 - m2) = m3 + 1 by omega] at h
    exact h hq3n hq3 fun j h1 h2 ↦ hst3 j h1 (by omega)
  have hD3 : Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 := fun j hj ↦ by
    have hq := inRange_ofNat (a := addrOf dtorsKeyLabel) hj (by decide)
    refine hmp3 _ (fun d d' hd h ↦ hy.mapped d d' hd _ (.inl hq) h)
      (fun g hg ↦ hy.not_own_mapped hg.1 (.inl hq))
      (.inr ⟨fun hc ↦ hap _ (off_dtors hq) (hcs _ hc),
        (dtors_apart hwa).2.1 _ hq,
        fun hw ↦ (hWn _ hw).elim (hap _ (off_dtors hq)) ((dtors_apart hwa).2.1 _ hq)⟩) ?_
    refine hy.mapped _ _ hR2 _ (.inl hq) ?_
    rw [hce.2.2.2.2.2.1 _ fun hf ↦ hap _ (off_dtors hq) (hfr _ hf)]
    exact hD1 j hj
  exact .inr (.inr ⟨m3, s3, by omega, hm3M, hback, hp3v, hoff3, hstk3, hmap3, hc3, hd3, hD3, hst3,
    dkept_of hy hG hdF hnm2 (by omega) hq3 (fun j h1 h2 ↦ hst3 j h1 (by omega)), hno3, hIS3, hlp3 hl2⟩)

/-- **A library call at a frame of the start that returns** (`lcall_upto_kf` with no end but `LibBack`). -/
theorem lcall_upto_k (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat} {Kp : BitVec 64 → Prop}
    (hy : StartHyp Call Lg R tp Kp (StartWr L i box tp wp num))
    (hstk : StartStackIn L i rt sp) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} {l : Label} (hl : lib (Kraken.label! l))
    {b : BitVec 64} {nF oF e : Nat} (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF)
    (ho8 : 8 ≤ oF) (hon : oF ≤ nF) (he2 : e + 8 ≤ startFrames) (hal : e % 16 = 8)
    {s1 : MachineState} (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF)
    (hdeep : rspOf s1.data = sp - BitVec.ofNat 64 e)
    (hstack : StartStack s1.data.dmem rt sp) (hdf : s1.data.df = false)
    (hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8)
    {s2 : MachineState} {m2 : Nat} (hce : CallEnd k j b nF oF (Kraken.label! l) s1 s2) (hinv2 : Inv s2)
    (hp2 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s2 m2) (hm2M : m2 ≤ M) {v : Nat}
    (hc2 : WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (v + o m2))
    {Kx : G → Prop} (hKx : ∀ k', m2 ≤ k' → k' ≤ M → Kx (r.s k').lib)
    {Wn : BitVec 64 → Prop} (hWn : ∀ q, Wn q → StackReg rt sp q ∨ InRange ((L.tb i) + L.errnoOff) 4 q)
    {Qp : MachineData → Prop}
    (hQp : ∀ m', Qp m' → (∀ r, calleeSaved r = true → reg m' r = reg s1.data r) ∧ m'.df = false ∧
      ∀ q, StkOf L i q → (s1.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    {Lw : G → Prop}
    (hstep : SiteOk L i rt b nF oF s1 →
      Lift.StepAt lib Call Spawn (L.tb i) (callF F L i rt s1.data Wn) R (fun g ↦ (Lg g ∧ Kx g) ∧ Lw g) s2
        (LibBack k j rt.budget s1.data (StkOf L i) Wn Qp) ∧
      Lift.AtomAt lib Call (L.tb i) (callW L i box) (StartRd L i box tp dp p wp np nl num) R
        (fun g ↦ Lg g ∧ Kx g) s2)
    (hw : ∀ k', m2 ≤ k' → k' ≤ M → (∀ j', m2 ≤ j' → j' < k' → ¬ Lift.IS r i j') → Lw (r.s k').lib)
    (hKi : KeptIn L i box tp dp p wp np nl num Kp := by exact KeptIn.b) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 s3, m2 ≤ m3 ∧ m3 < M ∧ LibBack k j rt.budget s1.data (StkOf L i) Wn Qp s3 ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R
          (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) (m3 + 1) ∧
        (∀ q, Kp q → StartOff L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        (∀ q, StkOf L i q → ¬ callStk s1.data rt.budget q → ¬ Wn q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
          (startDepth rt + 8) ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (v + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ∧
        (∀ j', m2 ≤ j' → j' ≤ m3 → StandsAt r i Inv j') ∧ DKept r i m2 (m3 + 1) ∧
        (∀ j', m2 ≤ j' → j' < m3 → ¬ Lift.IS r i j') ∧
        Lift.IS r i m3 ∧ ∀ Q : G → G → MachineState → Prop,
          (∀ g d, (Lg g ∧ Kx g) → Lw g → R s2.data.dmem d → Call.call (L.tb i) g (view s2 d) (Q g)) →
          ∃ l, Q (r.s m3).lib (r.s (m3 + 1)).lib l ∧
            view l ((r.s (m3 + 1)).view (arch lib Call Spawn) i) =
              view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i) ∧
            ∀ q, ¬ Call.own (r.s (m3 + 1)).lib q →
              ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = l.data.dmem.get? q :=
  (lcall_upto_kf (Fat := fun _ ↦ False) hsys hsp hy hstk hap hwa hG hcnt hnr hown hl hfr hnwf ho8 hon he2 hal
    hrsp hdeep hstack hdf hD1 hce hinv2 hp2 hm2M hc2 hKx hWn hQp
    (fun h ↦ ⟨DrainWalk.stepAt_mono (fun _ h ↦ .inl h) (hstep h).1, (hstep h).2⟩) hw hKi).imp_right
    fun h ↦ h.resolve_left fun ⟨_, _, _, _, hf, _⟩ ↦ hf

/-- **A library call at a frame of the start before the box's free, from the callee's entry to the view after its
return** (`lcall_upto_k` for the bytes kept while the box is live, `StartKeptB`, the callee's entry a state of the
guard by `InvOk`: a place of the library other than `free`'s, RSP in the 160 bytes below `sp`). -/
theorem lcall_upto_w (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hstk : StartStackIn L i rt sp) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} {l : Label} (hl : lib (Kraken.label! l)) (hlf : Kraken.label! l ≠ Kraken.label! glibcAlloc.free)
    {b : BitVec 64} {nF oF e : Nat} (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF)
    (ho8 : 8 ≤ oF) (hon : oF ≤ nF) (he : e ≤ 152) (hal : e % 16 = 8)
    {s1 : MachineState} (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF)
    (hdeep : rspOf s1.data = sp - BitVec.ofNat 64 e)
    (hstack : StartStack s1.data.dmem rt sp) (hdf : s1.data.df = false)
    (hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8)
    {s2 : MachineState} {m2 : Nat} (hce : CallEnd k j b nF oF (Kraken.label! l) s1 s2)
    (hp2 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s2 m2) (hm2M : m2 ≤ M)
    (hc2 : WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (2 + o m2))
    {Kx : G → Prop} (hKx : ∀ k', m2 ≤ k' → k' ≤ M → Kx (r.s k').lib)
    {Wn : BitVec 64 → Prop} (hWn : ∀ q, Wn q → StackReg rt sp q ∨ InRange ((L.tb i) + L.errnoOff) 4 q)
    {Qp : MachineData → Prop}
    (hQp : ∀ m', Qp m' → (∀ r, calleeSaved r = true → reg m' r = reg s1.data r) ∧ m'.df = false ∧
      ∀ q, StkOf L i q → (s1.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    {Lw : G → Prop}
    (hstep : SiteOk L i rt b nF oF s1 →
      Lift.StepAt lib Call Spawn (L.tb i) (callF F L i rt s1.data Wn) R (fun g ↦ (Lg g ∧ Kx g) ∧ Lw g) s2
        (LibBack k j rt.budget s1.data (StkOf L i) Wn Qp) ∧
      Lift.AtomAt lib Call (L.tb i) (callW L i box) (StartRd L i box tp dp p wp np nl num) R
        (fun g ↦ Lg g ∧ Kx g) s2)
    (hw : ∀ k', m2 ≤ k' → k' ≤ M → (∀ j', m2 ≤ j' → j' < k' → ¬ Lift.IS r i j') → Lw (r.s k').lib) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 s3, m2 ≤ m3 ∧ m3 < M ∧ LibBack k j rt.budget s1.data (StkOf L i) Wn Qp s3 ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R
          (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) (m3 + 1) ∧
        (∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        (∀ q, StkOf L i q → ¬ callStk s1.data rt.budget q → ¬ Wn q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
          (startDepth rt + 8) ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ∧
        (∀ j', m2 ≤ j' → j' ≤ m3 → StandsAt r i Inv j') ∧ DKept r i m2 (m3 + 1) ∧
        (∀ j', m2 ≤ j' → j' < m3 → ¬ Lift.IS r i j') ∧
        Lift.IS r i m3 ∧ ∀ Q : G → G → MachineState → Prop,
          (∀ g d, (Lg g ∧ Kx g) → Lw g → R s2.data.dmem d → Call.call (L.tb i) g (view s2 d) (Q g)) →
          ∃ l, Q (r.s m3).lib (r.s (m3 + 1)).lib l ∧
            view l ((r.s (m3 + 1)).view (arch lib Call Spawn) i) =
              view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i) ∧
            ∀ q, ¬ Call.own (r.s (m3 + 1)).lib q →
              ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = l.data.dmem.get? q := by
  have hnw := hstack.noWrap
  unfold NoWrap at hnw
  have hinv2 : Inv s2 := hI.call s2 (hce.1 ▸ hl) (by rw [hce.1]; exact hlf) (by
    rw [hce.2.2.1, hdeep]; unfold startDepth startFrames at hnw; unfold InRange; bv_omega)
  exact (lcall_upto_k hsys hsp hy hstk hap hwa hG hcnt hnr hown hl hfr hnwf ho8 hon
    (by unfold startFrames; omega) hal hrsp hdeep hstack hdf hD1 hce hinv2 hp2 hm2M hc2 hKx hWn hQp hstep
    hw).imp_right fun ⟨m3, s3, h1, h2, h3, h4, h5, rest⟩ ↦ ⟨m3, s3, h1, h2, h3, h4, fun q hq ↦ h5 q hq.1 hq.2, rest⟩

/-- **A library call at a frame of the start before the box's free, from the callee's entry to the view after its
return** (`lcall_upto_w` asking nothing more of the library's state). -/
theorem lcall_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hstk : StartStackIn L i rt sp) (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} {l : Label} (hl : lib (Kraken.label! l)) (hlf : Kraken.label! l ≠ Kraken.label! glibcAlloc.free)
    {b : BitVec 64} {nF oF e : Nat} (hfr : ∀ q, InRange b nF q → StackReg rt sp q) (hnwf : NoWrap b nF)
    (ho8 : 8 ≤ oF) (hon : oF ≤ nF) (he : e ≤ 152) (hal : e % 16 = 8)
    {s1 : MachineState} (hrsp : rspOf s1.data = b + BitVec.ofNat 64 oF)
    (hdeep : rspOf s1.data = sp - BitVec.ofNat 64 e)
    (hstack : StartStack s1.data.dmem rt sp) (hdf : s1.data.df = false)
    (hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8)
    {s2 : MachineState} {m2 : Nat} (hce : CallEnd k j b nF oF (Kraken.label! l) s1 s2)
    (hp2 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s2 m2) (hm2M : m2 ≤ M)
    (hc2 : WordAt ((r.s m2).view (arch lib Call Spawn) i) tp 8 (2 + o m2))
    {Kx : G → Prop} (hKx : ∀ k', m2 ≤ k' → k' ≤ M → Kx (r.s k').lib)
    {Wn : BitVec 64 → Prop} (hWn : ∀ q, Wn q → StackReg rt sp q ∨ InRange ((L.tb i) + L.errnoOff) 4 q)
    {Qp : MachineData → Prop}
    (hQp : ∀ m', Qp m' → (∀ r, calleeSaved r = true → reg m' r = reg s1.data r) ∧ m'.df = false ∧
      ∀ q, StkOf L i q → (s1.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    (hstep : SiteOk L i rt b nF oF s1 →
      Lift.StepA lib Call Spawn (L.tb i) (callF F L i rt s1.data Wn) (callW L i box)
        (StartRd L i box tp dp p wp np nl num) R (fun g ↦ Lg g ∧ Kx g) s2
        (LibBack k j rt.budget s1.data (StkOf L i) Wn Qp)) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 s3, m2 ≤ m3 ∧ m3 < M ∧ LibBack k j rt.budget s1.data (StkOf L i) Wn Qp s3 ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R
          (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) (m3 + 1) ∧
        (∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        (∀ q, StkOf L i q → ¬ callStk s1.data rt.budget q → ¬ Wn q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
          (startDepth rt + 8) ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) ∧
        (¬ WordAt ((r.s m2).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 →
          ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 :=
  (lcall_upto_w hsys hsp hy hstk hap hwa hG hI hcnt hnr hown hl hlf hfr hnwf ho8 hon he hal hrsp hdeep hstack hdf
    hD1 hce hp2 hm2M hc2 hKx hWn hQp (Lw := fun _ ↦ True)
    (fun hs ↦ ⟨stepAt_true (hstep hs).1, (hstep hs).2⟩) fun _ _ _ _ ↦ trivial).imp_right
    fun ⟨m3, s3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _⟩ ↦ ⟨m3, s3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **A library call through the GOT at `thread_start`'s frame, to the view after its return** (`tgot_upto`, then
`lcall_upto`). At `j`, the call of `l` (one of `threadSyms` or `startRtSyms`, a place of the library other than
`free`'s), from the state `s1` at a position at `m1`, the library's step given at every state the call instruction
reaches (`hstep`, with library states where `Kx` holds from `m1` on, its named writes `Wn`, its return `Qp` keeping the
callee-saved registers, the direction flag clear and the stack mapped): the start runs at `M`, or at `m3 + 1` it
stands on its view at `j + 1`, where the kept bytes off the stack and the `errno` word, and the stack's bytes outside
the call's stack and `Wn`, are as at `s1`, the stack, the count and `DTORS` mapped, the count as at `m1` and `DTORS`
still set. The call keeping the live blocks and keys by its contract (`hkeep`), `StageLib` holds after it as at `m1`
(`tgot_upto_st`'s steps off the library's places, `lcall_upto_w`'s one step). -/
theorem tcall_upto (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hlib : TextOk lib)
    {r : Run (arch lib Call Spawn)} {i n : Nat} {L : PoolLayout} {rt : Runtime}
    {sp box tp dp p wp np : BitVec 64} {num nl : Nat} {o : Nat → Nat} {M : Nat}
    (hy : StartHyp Call Lg R tp (StartKeptB L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWrO L i (L.tb i) box tp wp num q → ¬ F q) (hstk : StartStackIn L i rt sp)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {Inv : MachineState → Prop} (hG : Guard r i F R Lg Inv n n M) (hI : InvOk lib sp Inv)
    (hcnt : CountOn r i F tp o n M) (hnr : StartNoRead r i F L box n M)
    (hown : ∀ k q, k < M → InRange tp 8 q → ¬ Call.own (r.s (k + 1)).lib q)
    {k j : Nat} (hpl : Placed ProverX64V3Clmul.Runtime.ThreadStart.code k) {l : Label} {S' : Sym.SState}
    (hw : Sym.run ProverX64V3Clmul.Runtime.ThreadStart.code ProverX64V3Clmul.Runtime.ThreadStart.jumpTargets
      ((j + 1) :: ThreadStart.tOff) j (cGot l 88 8) = some [⟨[], S', .call l (j + 1)⟩])
    (hcl : CallLeaf S' 8) (hj : j ∉ (j + 1) :: ThreadStart.tOff)
    (hls : l ∈ threadSyms ++ startRtSyms) (hl : lib (Kraken.label! l))
    (hlf : Kraken.label! l ≠ Kraken.label! glibcAlloc.free)
    {s1 : MachineState} {m1 : Nat} (hT : ThreadStart.TAt k (sp - 80#64) j s1)
    (hstack : StartStack s1.data.dmem rt sp) (himg : ThreadImage s1.data.dmem)
    (hrt : ∀ l ∈ startRtSyms, WordAt s1.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hgnw : ∀ l ∈ threadSyms ++ startRtSyms, NoWrap (gotAddr l) 8) (hdf : s1.data.df = false)
    (hD1 : Mapped s1.data.dmem (addrOf dtorsKeyLabel) 8)
    (hp1 : SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R s1 m1) (hm1M : m1 ≤ M)
    (hc1 : WordAt ((r.s m1).view (arch lib Call Spawn) i) tp 8 (2 + o m1))
    (hd1 : ¬ WordAt ((r.s m1).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0)
    {Kx : G → Prop} (hKx : ∀ k', m1 ≤ k' → k' ≤ M → Kx (r.s k').lib)
    {Wn : BitVec 64 → Prop} (hWn : ∀ q, Wn q → StackReg rt sp q)
    {Qp : MachineData → Prop}
    (hQp : ∀ m', Qp m' → (∀ r, calleeSaved r = true → reg m' r = reg s1.data r) ∧ m'.df = false ∧
      ∀ q, StkOf L i q → (s1.data.dmem.get? q).isSome → (m'.dmem.get? q).isSome)
    (hstep : ∀ s2, CallEnd k j (sp - 80#64) 88 8 (Kraken.label! l) s1 s2 → SiteOk L i rt (sp - 80#64) 88 8 s1 →
      Lift.StepA lib Call Spawn (L.tb i) (callF F L i rt s1.data Wn) (callW L i box)
        (StartRd L i box tp dp p wp np nl num) R (fun g ↦ Lg g ∧ Kx g) s2
        (LibBack k j rt.budget s1.data (StkOf L i) Wn Qp))
    {K : G → Nat → Prop} {B : G → BitVec 64 → Nat → Prop} (hIB : ∀ s, Inv s → BoxLive sp s)
    (hdo : DtorsOthers r i F K n M) (hbo : BoxOthers r i F sp box B n M)
    (hkeep : ∀ s2, CallEnd k j (sp - 80#64) 88 8 (Kraken.label! l) s1 s2 → SiteOk L i rt (sp - 80#64) 88 8 s1 →
      ∀ g d, (Lg g ∧ Kx g) → R s2.data.dmem d →
        Call.call (L.tb i) g (view s2 d) fun g' _ ↦ LiveKept B K (fun _ ↦ False) g g')
    {j₁ j₂ : Nat} (hjj : j₁ ≤ j₂) (hL1 : StageLib r i n K B box j₁ m1) :
    RunsOk r i n F (StartRd L i box tp dp p wp np nl num) (StartPlace lib) M ∨
      ∃ m3 s3, m1 ≤ m3 ∧ m3 < M ∧ LibBack k j rt.budget s1.data (StkOf L i) Wn Qp s3 ∧
        SPos r i n (L.tb i) F (StartRd L i box tp dp p wp np nl num) R
          (view s3 ((r.s (m3 + 1)).view (arch lib Call Spawn) i)) (m3 + 1) ∧
        (∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        (∀ q, StkOf L i q → ¬ callStk s1.data rt.budget q → ¬ Wn q →
          ((r.s (m3 + 1)).view (arch lib Call Spawn) i).get? q = s1.data.dmem.get? q) ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (sp - BitVec.ofNat 64 (startDepth rt))
          (startDepth rt + 8) ∧
        WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) tp 8 (2 + o (m3 + 1)) ∧
        ¬ WordAt ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 0 ∧
        Mapped ((r.s (m3 + 1)).view (arch lib Call Spawn) i) (addrOf dtorsKeyLabel) 8 ∧
        StageLib r i n K B box j₂ (m3 + 1) := by
  -- the call instruction, a step on the frame reading the GOT slot
  rcases tgot_upto_st hsys hsp hlib hy hFW hstk hap hG hI hcnt hown hpl hw hcl hj hls hT hstack himg hrt hgnw hp1
      hm1M hc1 hd1 with
    hrun | ⟨m2, s2, hm2, hm2M, hce, hp2, hc2, hd2, hst2, hdk2⟩
  · exact .inl hrun
  have hL2 := StageLib.pure (j' := j₁) hsys hsp hIB hdo hbo (Nat.le_refl _) hp1.1.1.1 hm2 hm2M hp2.1.1.2.1 hst2 hdk2
    hL1
  -- the library's step
  have hsite : SiteOk L i rt (sp - 80#64) 88 8 s1 :=
    siteOk_of hstk hstack (tFrame hstack).1 (tFrame hstack).2.2 (Nat.le_refl _) (by decide) hT.rsp (e := 72)
      (by rw [hT.rsp]; bv_omega) (by decide) (by decide) hdf
  rcases lcall_upto_w (Lw := fun _ ↦ True) hsys hsp hy hstk hap hwa hG hI hcnt hnr hown hl hlf
      (tFrame hstack).1 (tFrame hstack).2.2 (Nat.le_refl _) (by decide) (e := 72) (by decide) (by decide) hT.rsp
      (by rw [hT.rsp]; bv_omega) hstack hdf hD1 hce hp2 hm2M hc2
      (fun k' hk hkM ↦ hKx k' (by omega) hkM) (fun q h ↦ .inl (hWn q h)) hQp
      (fun hs ↦ ⟨stepAt_true (hstep s2 hce hs).1, (hstep s2 hce hs).2⟩) (fun _ _ _ _ ↦ trivial) with
    hrun | ⟨m3, s3, hm3, hm3M, hback, hp3, hoff3, hstk3, hmap3, hc3, hd3, hD3, hst3, hdk3, hno3, -, hlp3⟩
  · exact .inl hrun
  obtain ⟨-, hkept, -, -⟩ := hlp3 (fun g g' _ ↦ LiveKept B K (fun _ ↦ False) g g')
    fun g d hg _ hd ↦ hkeep s2 hce hsite g d hg hd
  exact .inr ⟨m3, s3, by omega, hm3M, hback, hp3, hoff3, hstk3, hmap3, hc3, hd3 hd2, hD3,
    StageLib.span hIB hdo hbo hjj hp2.1.1.1 (by omega) (by omega) hp3.1.1.2.1
      (ownOn_call (D := fun _ ↦ False) hm3 hno3 hdk3 hkept fun _ h ↦ h.elim)
      (fun k' h1 h2 ↦ hst3 k' h1 (by omega)) hL2⟩

/-- **The facts of a stage from 40 on but the box, carried to `d'`** (after a library call, with `tcall_upto`; the
box, freed at 66, is `facts_call`'s): the kept bytes off the stack and the `errno` word as at `d`, the stack, the
count and `DTORS` mapped. -/
theorem factsC_call {L : PoolLayout} {i : Nat} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {num nl : Nat}
    (htls : StartTlsIn L i (L.tb i)) (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {d d' : DataMem}
    (hoff : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
      d'.get? q = d.get? q)
    (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)) (hcnt : Mapped d' tp 8)
    (hD : Mapped d' (addrOf dtorsKeyLabel) 8)
    (common : StartCommon rt sp (L.tb i) tp p wp np nl d)
    (hooks : HooksTls d (L.tb i)) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tb i) tp p wp np nl d' ∧ HooksTls d' (L.tb i) ∧ StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat := by
  have hX := factsOff_errno hwa
  have hXt := (errno_pairs hwa).1
  have hh0 : (spawnHooksDtpoffLabel, 9) ∈ startTlsWords :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc0 : (currentDtpoffLabel, 8) ∈ startTlsWords := List.mem_cons_self
  have htm : ∀ w ∈ startTlsWords, Mapped d' (blockOf (L.tb i) (addrOf w.1)) w.2 := fun w hw ↦
    mp_tr (common.tlsMap w hw).1 (by have := (common.tlsMap w hw).2; unfold NoWrap at this; omega)
      fun q hq ↦ hoff q (ko_tls (htls w hw q hq)) (hXt w hw q hq)
  exact ⟨common_trX hX hoff common htm hmap hcnt hD,
    ⟨wa_tr hooks.1 (by decide) fun q hq ↦ hoff q (ko_tls (htls _ hh0 q (in_wide hq (by decide))))
        (hXt _ hh0 q (in_wide hq (by decide))),
      wa_tr hooks.2 (by decide) fun q hq ↦
        hoff q (ko_tls (htls _ hh0 q (in_sub (o := 8) hq (by decide) (by decide))))
          (hXt _ hh0 q (in_sub (o := 8) hq (by decide) (by decide)))⟩,
    record_trX hX hoff record,
    wa_tr current (by decide) fun q hq ↦ hoff q (ko_tls (htls _ hc0 q hq)) (hXt _ hc0 q hq)⟩

/-- **The facts of a stage from 40 on, carried to `d'`** (after a library call, with `tcall_upto`): `factsC_call`
and the box, off the `errno` word. -/
theorem facts_call {L : PoolLayout} {i : Nat} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {num nl : Nat}
    (htls : StartTlsIn L i (L.tb i)) (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    {d d' : DataMem}
    (hoff : ∀ q, KO L i box tp dp p wp np nl num q → ¬ InRange ((L.tb i) + L.errnoOff) 4 q →
      d'.get? q = d.get? q)
    (hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8)) (hcnt : Mapped d' tp 8)
    (hD : Mapped d' (addrOf dtorsKeyLabel) 8)
    (common : StartCommon rt sp (L.tb i) tp p wp np nl d) (boxW : StartBox d box tp dp p num)
    (hooks : HooksTls d (L.tb i)) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tb i) tp p wp np nl d' ∧ StartBox d' box tp dp p num ∧ HooksTls d' (L.tb i) ∧
      StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat :=
  let ⟨h1, h2, h3, h4⟩ := factsC_call htls hwa hoff hmap hcnt hD common hooks record current
  ⟨h1, box_trX (factsOff_errno hwa) hoff (errno_box hwa) boxW, h2, h3, h4⟩

/-- **After a frame walk**: the facts of a stage from 40 on but the box, carried from `d` to `d'`, which differ only
on the frame at `b` (`SameOutside`, the frame in the start's stack region and mapped on `d'`). -/
theorem factsC_frame {L : PoolLayout} {i : Nat} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {num nl : Nat}
    (htls : StartTlsIn L i (L.tb i)) (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {b : BitVec 64} {len : Nat}
    (hfr : ∀ q, InRange b len q → StackReg rt sp q) {d d' : DataMem}
    (hso : SameOutside d d' (InRange b len)) (hfm : Mapped d' b len)
    (common : StartCommon rt sp (L.tb i) tp p wp np nl d)
    (hooks : HooksTls d (L.tb i)) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tb i) tp p wp np nl d' ∧ HooksTls d' (L.tb i) ∧ StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat := by
  have hmap : Mapped d' (sp - BitVec.ofNat 64 (startDepth rt)) (startDepth rt + 8) := fun j hj ↦ by
    by_cases hf : InRange b len (sp - BitVec.ofNat 64 (startDepth rt) + BitVec.ofNat 64 j)
    · obtain ⟨he, hlt⟩ := eq_add_of_inRange hf
      rw [he]; exact hfm _ hlt
    · rw [hso _ hf]; exact common.stack.mapped j hj
  exact factsC_call htls hwa (fun q hq _ ↦ hso q fun hf ↦ hap q hq.2 (hfr q hf)) hmap
    (mp_tr common.handle.cnt (by decide) fun q hq ↦ hso q fun hf ↦ hap q (off_tp (in_wide hq (by decide))) (hfr q hf))
    (mp_tr common.dtors (by decide) fun q hq ↦ hso q fun hf ↦ hap q (off_dtors hq) (hfr q hf))
    common hooks record current

/-- **After a frame walk**: the facts of a stage from 40 on, carried from `d` to `d'`, which differ only on the
frame (`SameOutside`, the frame mapped on `d'`). -/
theorem facts_frame {L : PoolLayout} {i : Nat} {rt : Runtime} {sp box tp dp p wp np : BitVec 64} {num nl : Nat}
    (htls : StartTlsIn L i (L.tb i)) (hwa : StartWordsApart L i (L.tb i) box tp dp p wp np nl num)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num) {d d' : DataMem}
    (hso : SameOutside d d' (InRange (sp - 80#64) 88)) (hfm : Mapped d' (sp - 80#64) 88)
    (common : StartCommon rt sp (L.tb i) tp p wp np nl d) (boxW : StartBox d box tp dp p num)
    (hooks : HooksTls d (L.tb i)) (record : StartRecord d p wp num)
    (current : WordAt d (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat) :
    StartCommon rt sp (L.tb i) tp p wp np nl d' ∧ StartBox d' box tp dp p num ∧ HooksTls d' (L.tb i) ∧
      StartRecord d' p wp num ∧
      WordAt d' (blockOf (L.tb i) (addrOf currentDtpoffLabel)) 8 (tp + 16#64).toNat :=
  have hfr := (tFrame common.stack).1
  let ⟨h1, h2, h3, h4⟩ := factsC_frame htls hwa hap hfr hso hfm common hooks record current
  ⟨h1, box_tr (fun q hq ↦ hso q fun hf ↦ hap q hq.2 (hfr q hf)) boxW, h2, h3, h4⟩

end

end ProverAsm.Threads.Start
