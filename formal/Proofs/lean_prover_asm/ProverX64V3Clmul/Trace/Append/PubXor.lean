module

public import ProverX64V3Clmul.Trace.Append.Publish

/-!
# `XOR`'s job's head, in `RowSet::append` (x86-64)

`XOR`'s publication (`xorPSeg`, from `.LBB507_45`) is the other tables' but for its head, which
finds `IN_TASK`'s address itself: the job's words written, `__tls_get_addr` called on `IN_TASK`'s
`tls_index` (`inTaskTlsld`, through `__tls_get_addr@PLT`), and `IN_TASK` at the thread's TLS block
`tb` plus its `@DTPOFF` (`xorIt`). Two walks (`Tbl.wXpre`, `Tbl.wXpost`) around the call:

- `xpre` (0): the job's words (`F + 96` to `F + 152`), R15 the task count, RDI the `tls_index`, the
  call;
- `xpost` (`Tbl.xTls`): `IN_TASK`'s address at `F + 8`, `IN_TASK` checked and set, `TOPOLOGY`;
  fewer than two tasks or threads to the inline path, else to `POOL` (`Tbl.pPool`).

The call keeps what the resize keeps (`RsRt.tls`, at the runtime's new state `σ'`) and changes the
job's memory only in the frame's words, the futex wake's stack, the runtime's memory and unmapped
bytes (`XCall`). From `POOL` the publication is the other tables' (`pub_pool`).

**`xpublish_at`**: from the job (`PStart`), under `__tls_get_addr`'s contract (`TlsGetAddrSpec`,
through its PLT entry, `PltJmp`) and the futex wake's, the machine reaches `drain`'s call (`PCall`)
or the inline path (`PInline`), from the memory and the runtime's state after the call.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

public section

section
variable [Kraken.Labels]

/-- `IN_TASK`'s address in the thread whose block of thread-local storage is at `tb`. -/
abbrev xorIt (tb : BitVec 64) : BitVec 64 := tb + addrOf inTaskDtpoff

/-- What `XOR`'s call of `__tls_get_addr` takes at the dispatch's entry memory `d`: `IN_TASK`'s
`tls_index`'s 16 bytes data memory that does not wrap around, its offset word `0`, and among the
bytes `K` that the dispatch keeps. -/
structure XTls (K : BitVec 64 → Prop) (d : DataMem) : Prop where
  mapped : Mapped d (addrOf inTaskTlsld) 16
  noWrap : NoWrap (addrOf inTaskTlsld) 16
  off : WordAt d (addrOf inTaskTlsld + 8#64) 8 0
  keep : ∀ i < 16, K (addrOf inTaskTlsld + BitVec.ofNat 64 i)

end

/-- **`XOR`'s call of `__tls_get_addr`'s effect**, from the job's memory `d0` (the runtime at `σ`)
to the memory after the call `d2` (at `σ'`): the live blocks unchanged, the runtime owning only what
it owned and bytes unmapped in `d0`, data memory kept, and changed only in the frame's words, the
futex wake's stack, the runtime's memory and bytes unmapped in `d0`; the threads the same. -/
def XCall (F : BitVec 64) (Sw : Nat) (σ σ' : RtState) (d0 d2 : DataMem) : Prop :=
  σ'.live = σ.live ∧ (∀ q, σ'.own q → σ.own q ∨ (d0.get? q).isNone) ∧ Kept d0 d2 ∧
    SameOutside d0 d2 (fun q ↦ frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨ (d0.get? q).isNone) ∧
    SameThreads σ σ'

theorem inLive_congr {σ σ' : RtState} (h : σ'.live = σ.live) {q : BitVec 64} : InLive σ' q ↔ InLive σ q := by
  unfold InLive; rw [h]

/-- What `XCall` changes is in no live block and, below `F + 168`, the frame's words or the futex
wake's stack. -/
theorem XCall.w_ok [Kraken.Labels] {rt : Runtime} {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {d0 : DataMem}
    (hr : RsRt rt S m0 F K hb σ d0) (hF : FrameFit S F) (hsw : Sw ≤ S) {q : BitVec 64}
    (hq : frameW .xor F q ∨ wakeSt F Sw q ∨ σ.own q ∨ (d0.get? q).isNone) :
    ¬ InLive σ q ∧ (low F S q → frameW .xor F q ∨ wakeSt F Sw q) := by
  rcases hq with h | h | h | h
  · exact ⟨fun hl ↦ (hr.lowOk q (frameW_low hF h)).2.2 hl, fun _ ↦ .inl h⟩
  · exact ⟨fun hl ↦ (hr.lowOk q (wakeSt_low hF hsw h)).2.2 hl, fun _ ↦ .inr h⟩
  · exact ⟨fun hl ↦ hl.not_own hr.rt.2.1 h, fun hl ↦ absurd h (hr.lowOk q hl).2.1⟩
  · exact ⟨fun hl ↦ isSome_not_isNone (hl.mapped hr.rt.2.1) h,
      fun hl ↦ absurd h (isSome_not_isNone (hr.lowOk q hl).1)⟩

/-- **A live byte off the frame and the stack below it survives `XCall`**: as before the call, and
still live. -/
theorem XCall.keepLive [Kraken.Labels] {rt : Runtime} {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ σ' : RtState} {d0 d2 : DataMem}
    (hr : RsRt rt S m0 F K hb σ d0) (hF : FrameFit S F) (hsw : Sw ≤ S) (hx : XCall F Sw σ σ' d0 d2)
    {q : BitVec 64} (hl : InLive σ q) (hnl : ¬ low F S q) : d2.get? q = d0.get? q ∧ InLive σ' q :=
  ⟨hx.2.2.2.1 q fun h ↦ by
    rcases h with h | h | h | h
    · exact hnl (frameW_low hF h)
    · exact hnl (wakeSt_low hF hsw h)
    · exact hl.not_own hr.rt.2.1 h
    · exact isSome_not_isNone (hl.mapped hr.rt.2.1) h,
    (inLive_congr hx.1).mpr hl⟩

/-! ## The runtime across the call -/

/-- **A call's runtime precondition on the futex wake's stack** (`Sw ≤ S` bytes below the return
slot `F - 8`, and the slot). -/
theorem RsRt.rtPreW [Kraken.Labels] {rt : Runtime} {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ : RtState} {m : MachineData}
    (hr : RsRt rt S m0 F K hb σ m.dmem) (hy : RHyp S F K hb) (hsw : Sw ≤ S) (hrsp : rspOf m = F - 8#64) :
    RtPre rt Sw σ m := by
  have hsl : ∀ q, scratchRet m Sw q → low F S q := fun q hq ↦
    wakeSt_low hy.frame hsw (by unfold scratchRet at hq; rw [hrsp] at hq; exact hq)
  exact ⟨StackOk.mono (hr.rtPre hy hrsp).1 hsw, hr.rt.1, hr.rt.2.1, fun q hq ↦ (hr.lowOk q (hsl q hq)).2.1,
    hr.rt.2.2, fun l hl i hi hin ↦ hy.got l hl i hi (hsl _ hin)⟩

/-- **After `__tls_get_addr`** at the return slot `F - 8`, its stack the futex wake's: what the resize
keeps, at the runtime's new state `σ'` with the same live blocks; data memory kept, and changed only
in the runtime's memory, the futex wake's stack and unmapped bytes. -/
theorem RsRt.tls [Kraken.Labels] {rt : Runtime} {S Sw : Nat} {m0 : MachineData} {F : BitVec 64}
    {K : BitVec 64 → Prop} {hb : BitVec 64} {σ σ' : RtState} {m m' : MachineData}
    (hr : RsRt rt S m0 F K hb σ m.dmem) (hy : RHyp S F K hb) (hsw : Sw ≤ S) (hrsp : rspOf m = F - 8#64)
    (hp : RtPost rt Sw σ σ' (fun _ ↦ False) m m') (hlive : σ'.live = σ.live) :
    RsRt rt S m0 F K hb σ' m'.dmem ∧ Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun q ↦ σ.own q ∨ wakeSt F Sw q ∨ (m.dmem.get? q).isNone) := by
  obtain ⟨hsv, hinv', hla', hso, hown', hgs', -⟩ := hp
  have hF := hy.frame
  have hso' : SameOutside m.dmem m'.dmem (fun q ↦ σ.own q ∨ wakeSt F Sw q ∨ (m.dmem.get? q).isNone) :=
    fun q hq ↦ hso q fun h ↦ by
      rcases h with h | h | h | h
      · exact hq (.inl h)
      · refine hq (.inr (.inl ?_))
        unfold scratch at h
        rw [hrsp] at h
        unfold wakeSt
        unfold InRange at h ⊢
        omega
      · exact h
      · exact hq (.inr (.inr h))
  have hkeep : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ low F S q →
      m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 ↦
    hso' q fun h ↦ h.elim h1 fun h ↦ h.elim (fun h ↦ h3 (wakeSt_low hF hsw h)) (isSome_not_isNone h2)
  have hown : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun q h1 h2 h ↦ by
    rcases hown' q h with h | h | h
    · exact h2 h
    · exact isSome_not_isNone h1 h
    · exact h
  have hnl : ∀ q, ¬ InLive σ q → ¬ InLive σ' q := fun q h h' ↦ h ((inLive_congr hlive).mp h')
  refine ⟨⟨⟨hinv', hla', hgs'⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_,
    fun q hq ↦ hsv.2 q (hr.kept q hq)⟩, hsv.2, hso'⟩
  · obtain ⟨h1, h2, h3⟩ := hr.lowOk q hq
    exact ⟨hsv.2 q h1, hown q h1 h2, hnl q h3⟩
  · obtain ⟨h1, h2, h3⟩ := hr.hdrOk q hq
    exact ⟨hsv.2 q h1, hown q h1 h2, hnl q h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hr.keep q hq
    have hm : (m.dmem.get? q).isSome := by rw [h1]; exact h2
    exact ⟨(hkeep q h3 hm (hy.keepLow q hq)).trans h1, h2, hown q hm h3, hnl q h4⟩

/-! ## The walks' leaves -/

/-- The job's head to `__tls_get_addr`'s call: only the frame written, at the return slot and the
job's words; RSP the return slot, RDI `IN_TASK`'s `tls_index`, R15 the task count. -/
abbrev XprePost (S' : SState) : Prop :=
  writesIn [0] S' = true ∧ keepsOff 0 176 [(0, 8), (104, 136), (144, 160)] S'.mem = true ∧
    wroteAt 0 (96 + 8) 8 (.ptr 0 144) S'.mem = true ∧ wroteAt 0 (104 + 8) 8 (.reg .r13) S'.mem = true ∧
    wroteAt 0 (112 + 8) 8 (.reg .rax) S'.mem = true ∧ wroteAt 0 (120 + 8) 8 (.reg .r13) S'.mem = true ∧
    wroteAt 0 (136 + 8) 8 (.ptr 0 64) S'.mem = true ∧ wroteAt 0 (144 + 8) 8 (.ptr 0 112) S'.mem = true ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ S'.reg .rdi = some (.label inTaskTlsld) ∧
    S'.reg .r15 = some (.load 0 80 8)

/-- `xpre`'s leaf: no condition, `__tls_get_addr@PLT`'s call, back at `Tbl.xTls`. -/
theorem Tbl.xpre_ok : Tbl.xor.xpre0.conds = [] ∧
    Tbl.xor.xpre0.stop = .call "__tls_get_addr@PLT" Tbl.xTls ∧ XprePost Tbl.xor.xpre0.S := by
  leaf_facts

/-- Fewer than two tasks, R15 the count (`XOR`). -/
def xN : SBool := .cmp .ult .W64 (.reg .r15) (.lit 2)

/-- The job's head from `__tls_get_addr`'s call, after its three live leaves: the frame written only
at `F + 8`, with `IN_TASK`'s address (RAX plus its `@DTPOFF`), `IN_TASK` set; RSP the frame, R15
kept. -/
abbrev XPost (S' : SState) : Prop :=
  writesIn [0, 1] S' = true ∧ keepsOff 0 176 [(16, 24)] S'.mem = true ∧
    wroteAt 0 (8 + 8) 8 (.bin .add .W64 (.reg .rax) (.label inTaskDtpoff)) S'.mem = true ∧
    wroteAt 1 0 1 (.lit 1) S'.mem = true ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .r15 = some (.reg .r15)

/-- `xpost`'s leaves: `IN_TASK` set or `TOPOLOGY` uninitialized, ruled out; fewer than two tasks or
threads, to the inline path; else to `POOL`. -/
theorem Tbl.xpost_ok :
    Tbl.xor.xpost0.conds[0]? = some (pubIt, true) ∧ Tbl.xor.xpost0.stop.noRet ∧
    Tbl.xor.xpost1.conds[0]? = some (pubTopo, true) ∧ Tbl.xor.xpost1.stop.noRet ∧
    (Tbl.xor.xpost2.conds[0]? = some (xN, true) ∧ Tbl.xor.xpost2.stop = .out Tbl.xor.lInline ∧
      XPost Tbl.xor.xpost2.S) ∧
    (Tbl.xor.xpost3.conds[0]? = some (pubT, true) ∧ Tbl.xor.xpost3.stop = .out Tbl.xor.lInline ∧
      XPost Tbl.xor.xpost3.S) ∧
    Tbl.xor.xpost4.conds[0]? = some (pubT, false) ∧ Tbl.xor.xpost4.conds[1]? = some (xN, false) ∧
      Tbl.xor.xpost4.stop = .at Tbl.xor.pPool ∧ XPost Tbl.xor.xpost4.S := by
  leaf_facts

theorem Tbl.xor_xpost_sub (i : Nat) (h : ∃ ab ∈ [((16 : Nat), (24 : Nat))], ab.1 ≤ i ∧ i < ab.2) :
    Tbl.xor.FwOff i := by
  unfold Tbl.FwOff
  simp [Tbl.fws] at h ⊢
  omega

/-! ## The head -/

section
variable [Host]

/-- **`XOR`'s job's head**: from the job (`PStart`, the runtime at `σ` in its memory as the resize
keeps it), the job's words written and `__tls_get_addr` called on `IN_TASK`'s `tls_index`, then
`IN_TASK` checked and set: at `POOL` (`P25`) or the inline path (`PInline`), from the memory `d2` and
the runtime's state `σ'` after the call (`XCall`, `RsRt`). -/
theorem xpub_head {k : Nat} (hp : Placed Tbl.xor.pseg k) {rt : Runtime} {S Sw Sd : Nat} {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt Sw tb) (hplt : PltJmp "__tls_get_addr") {m0 : MachineData}
    {K Kp : BitVec 64 → Prop} {F hb cell : BitVec 64} {T w0 : Nat} {σ0 σ : RtState} (hy : RHyp S F K hb)
    (he : PubEntry .xor S Sw Sd F (xorIt tb) cell T w0 σ0 K Kp m0.dmem) (hx : XTls K m0.dmem) {n C : Nat}
    {dp : BitVec 64} {st : MachineState} (hrs : RsRt rt S m0 F K hb σ st.data.dmem)
    (h : PStart .xor k F (xorIt tb) n C dp st.data.dmem st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ' d2, XCall F Sw σ σ' st.data.dmem d2 ∧
      RsRt rt S m0 F K hb σ' d2 ∧
      (P25 .xor k F (xorIt tb) n C dp T d2 st' ∨ PInline .xor F (xorIt tb) n C dp T d2 st')) st := by
  obtain ⟨hpc, hrsp, hdf, -, hr13, hC64, hrax, -, hn⟩ := h
  obtain ⟨-, x0s, hwi, hko, w96, w104, w112, w120, w136, w144, hsp, hdi, h15⟩ := Tbl.xpre_ok
  have hF := hy.frame
  have hsw := he.sw
  have hn64 : n < 2 ^ 64 := lt_of_wordAt hn
  set d0 := st.data.dmem
  -- The walk to the call: region 0 the frame.
  let env : Env := Env.ofMachine st.data [(F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (k + Tbl.xTls)).toBitVec
  have hfm : Mapped d0 (F - 8#64) 176 := fun i hi ↦ (hrs.lowOk _ (hF.frame_low hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env headS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
    rw [hrsp, fb_add8]
  have hb0 : env.regions[0]? = some (F - 8#64, 176) := rfl
  refine walk_then hp Tbl.wXpre hwf.toWFRo ⟨by show Tbl.xor.xpre0.stop.RetOk env k; rw [x0s]; rfl, trivial⟩
    hpc hm0 ⟨?_, trivial⟩
  rintro st1 ⟨hm1, -, hpc1⟩
  rw [x0s] at hpc1
  set d1 := st1.data.dmem
  have hk01 : Kept d0 d1 := hm1.kept hwf
  -- The walk writes the frame's return slot and job words only.
  have hso01 : SameOutside d0 d1 (fun q ↦ frameW .xor F q ∨ wakeSt F Sw q) := fun q hq ↦
    frame_same hm1 hwf.toWFRo hb0 (rs := []) hwi
      (P := fun i ↦ ∃ ab ∈ [((0 : Nat), (8 : Nat)), (104, 136), (144, 160)], ab.1 ≤ i ∧ i < ab.2)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab h ↦ hP ⟨ab, hab, h⟩)
      (fun hin ⟨ab, hab, h1, h2⟩ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl | rfl
        · exact hq (.inr (ret_wakeSt hF hsw hin h2))
        · exact hq (.inl (frameW_of_off hF hin ⟨(96, 32), by simp [Tbl.fws], by dsimp only at h1 h2 ⊢; omega⟩))
        · exact hq (.inl (frameW_of_off hF hin ⟨(136, 16), by simp [Tbl.fws], by dsimp only at h1 h2 ⊢; omega⟩)))
      (fun r hr ↦ by cases hr)
  have hWlow : ∀ q, frameW .xor F q ∨ wakeSt F Sw q → low F S q := fun q h ↦
    h.elim (frameW_low hF) (wakeSt_low hF hsw)
  have hrs1 : RsRt rt S m0 F K hb σ d1 :=
    hrs.of_agree hy hk01 fun q hl _ _ ↦ hso01 q fun h ↦ hl (hWlow q h)
  have hrsp1 : rspOf st1.data = F - 8#64 := (hm1.regs .rsp (.ptr 0 0) hsp).trans (add_ofInt_zero _)
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsld := hm1.regs .rdi _ hdi
  -- The job's words.
  have hr13' : ((Sym.reg .r13).eval env).toNat = C := by
    show (reg st.data .r13).toNat = C
    have h13 : reg st.data .r13 = BitVec.ofNat 64 C := hr13
    rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
  have hpt : ∀ (x : Int) (o : Nat), BitVec.ofInt 64 x = 8#64 + BitVec.ofNat 64 o →
      (Sym.ptr 0 x).eval env = slot F o := fun x o h ↦ fb_ofInt F o h
  have hfr1 : PFrame F C dp d1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := frame_write hm1 hb0 (o := 96) (by omega) (wroteAt_get w96)
      rwa [hpt 144 136 (by decide)] at this
    · have := frame_write hm1 hb0 (o := 104) (by omega) (wroteAt_get w104)
      rwa [hr13'] at this
    · have := frame_write hm1 hb0 (o := 112) (by omega) (wroteAt_get w112)
      rwa [show (Sym.reg .rax).eval env = dp from hrax] at this
    · have := frame_write hm1 hb0 (o := 120) (by omega) (wroteAt_get w120)
      rwa [hr13'] at this
    · have := frame_write hm1 hb0 (o := 136) (by omega) (wroteAt_get w136)
      rwa [hpt 64 56 (by decide)] at this
    · have := frame_write hm1 hb0 (o := 144) (by omega) (wroteAt_get w144)
      rwa [hpt 112 104 (by decide)] at this
  -- `IN_TASK`'s `tls_index`: kept since the entry.
  have hidx : ∀ i < 16, d1.get? (addrOf inTaskTlsld + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf inTaskTlsld + BitVec.ofNat 64 i) := fun i hi ↦
    (hso01 _ fun h ↦ hy.keepLow _ (hx.keep i hi) (hWlow _ h)).trans (hrs.keep _ (hx.keep i hi)).1
  have hidxM : Mapped d1 (addrOf inTaskTlsld) 16 := fun i hi ↦ by rw [hidx i hi]; exact hx.mapped i hi
  have hidxW : WordAt d1 (addrOf inTaskTlsld + 8#64) 8 0 := hx.off.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hidx (8 + i) (by omega)
  have hspec := TlsGetAddrSpec.plt htls hplt σ
  refine call_leaf (env := env) hpc1 hspec ⟨hrs1.rtPreW hy hsw hrsp1, by rw [hrdi1]; exact hidxM,
    by rw [hrdi1]; exact hx.noWrap, hm1.df.trans hdf⟩ fun st2 hpc2 hrsp2 ⟨⟨σ', hpost, hlive, hrax2, _⟩, hdf2⟩ ↦ ?_
  obtain ⟨hrs2, hk12, hso12⟩ := hrs1.tls hy hsw hrsp1 hpost hlive
  set d2 := st2.data.dmem
  have hsv := hpost.1
  have hrsp2' : reg st2.data .rsp = F := by
    show rspOf st2.data = F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hrax2' : reg st2.data .rax = tb := by
    rw [hrax2, hrdi1, hidxW.2]
    exact BitVec.add_zero _
  have hr15 : reg st2.data .r15 = BitVec.ofNat 64 n :=
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (frame_load rfl rfl hn))
  -- The call's effect from the job's memory.
  have hnone : ∀ q, (d1.get? q).isNone → (d0.get? q).isNone := fun q h ↦ by
    cases e : d0.get? q
    · rfl
    · have := hk01 q (by rw [e]; rfl)
      exact absurd h (isSome_not_isNone this)
  have hxc : XCall F Sw σ σ' d0 d2 := by
    refine ⟨hlive, fun q hq ↦ ?_, fun q hq ↦ hk12 q (hk01 q hq), fun q hq ↦ ?_, hpost.2.2.2.2.2.2⟩
    · rcases hpost.2.2.2.2.1 q hq with h | h | h
      · exact .inl h
      · exact .inr (hnone q h)
      · exact h.elim
    · rw [hso12 q fun h ↦ ?_, hso01 q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inl h))]
      rcases h with h | h | h
      · exact hq (.inr (.inr (.inl h)))
      · exact hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inr (hnone q h))))
  have hfr2 : PFrame F C dp d2 := hfr1.of_agree fun o i h1 h2 ↦ hso12 _ fun h ↦ by
    have hl := hF.slot_low (o := o) (i := i) (by omega)
    obtain ⟨hs, ho, -⟩ := hrs1.lowOk _ hl
    rcases h with h | h | h
    · exact ho h
    · exact slot_not_wakeSt hF hsw (by omega) h
    · exact isSome_not_isNone hs h
  -- The publication's hypotheses after the call.
  have hy' := he.phyp hy hrs2
  have hpub := hy'.pub
  set it := xorIt tb
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts hpub.topo
  have hitLow : ∀ i < 1, ¬ low F S (it + BitVec.ofNat 64 i) := fun i hi hl ↦
    hy'.lowPub _ hl (.inr (.inl (inRange_off0 hi (by decide))))
  have htopoLow : ∀ i < topoBytes, ¬ low F S (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi hl ↦
    hy'.lowPub _ hl (.inl (.inl (inRange_off0 hi (by decide))))
  have hitTopo : Apart it 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have e := eq_of_inRange_one hin
      exact hpub.itStatics (e ▸ .inl (inRange_off0 hi (by decide)))
  -- The walk from the call: region 0 the frame, region 1 `IN_TASK`, region 2 `TOPOLOGY`.
  let env2 : Env := { Env.ofMachine st2.data [(F - 8#64, 176), (it, 1), (addrOf topologyLabel, topoBytes)]
    with roRegions := [2] }
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro (env := env2) ⟨⟨fun i hi ↦ (hy'.lowOk _ (hF.frame_low hi)).1, hF.noWrap⟩,
      ⟨hpub.inTask.1, it.isLt⟩, ⟨TopologyAt.mapped hpub.topo, hpub.topoNw⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env2, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hF.apart (by decide) hitLow
      · exact hF.apart (by decide) htopoLow
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (hF.apart (by decide) hitLow)
      · exact hitTopo
  have hm2 : Match env2 (pubS .xor) st2.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st2.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp2', fb_add8]
    · show BinOp.apply .add .W64 (reg st2.data .rax) (Kraken.label! inTaskDtpoff).toBitVec = it + BitVec.ofInt 64 0
      rw [hrax2', add_ofInt_zero, add_apply]
      rfl
  have hL1 : env2.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt d2 (it + BitVec.ofNat 64 0) 1 0; rw [add_ofNat_zero]; exact hpub.inTask)
  have hL2 : env2.load 2 16 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt d2 (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
                  exact TopologyAt.once hpub.topo)
  have hLp : env2.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt d2 (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env2.load 2 8 8 = BitVec.ofNat 64 eff :=
    eval_load (by show WordAt d2 (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff; exact heff)
  have c_it : pubIt.eval env2 = false := by
    show (!CmpOp.apply .eq .W8 (env2.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : pubTopo.eval env2 = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env2.load 2 16 4) (env2.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : xN.eval env2 = decide (n < 2) := by
    show CmpOp.apply .ult .W64 (reg st2.data .r15) (BitVec.ofNat 64 2) = _
    rw [hr15, ult_apply hn64 (by decide)]
  have c_T : pubT.eval env2 = decide (T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env2.load 2 8 8) (env2.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env2.load 2 8 8) (env2.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    have hT64 := hy'.tlt
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The memory after the walk: `F + 8` and `IN_TASK` written.
  have hb20 : env2.regions[0]? = some (F - 8#64, 176) := rfl
  have post : ∀ {S' : SState} {d : MachineData}, Match env2 S' d → XPost S' →
      reg d .rsp = F ∧ d.df = false ∧ PFrame F C dp d.dmem ∧ ItSet .xor F it d.dmem ∧ Kept d2 d.dmem ∧
        SameOutside d2 d.dmem (fun q ↦ frameW .xor F q ∨ InRange it 1 q ∨ False) ∧ PNAt .xor F n d := by
    intro S' d hm ⟨hwi', hfw, w8, wit, hsp', h15'⟩
    have same : ∀ q, (InRange (F - 8#64) 176 q →
        ¬ ∃ ab ∈ [((16 : Nat), (24 : Nat))], ab.1 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < ab.2) →
        ¬ InRange it 1 q → d.dmem.get? q = d2.get? q := fun q h1 h2 ↦
      frame_same hm hwf2 hb20 (rs := [1]) hwi'
        (P := fun i ↦ ∃ ab ∈ [((16 : Nat), (24 : Nat))], ab.1 ≤ i ∧ i < ab.2)
        (fun i hi hP ↦ keepsOff_none hfw hi fun ab hab h ↦ hP ⟨ab, hab, h⟩) h1
        (fun r hr b sz hb hin ↦ by
          rw [List.mem_singleton] at hr
          subst hr
          cases hb
          exact h2 hin)
    refine ⟨(hm.regs .rsp _ hsp').trans (fb_add8 F), hm.df.trans hdf2, hfr2.of_agree fun o i h1 h2 ↦ ?_, ?_,
      hm.kept_ro hwf2, fun q hq ↦ ?_, ?_⟩
    · have hl := hF.slot_low (o := o) (i := i) (by omega)
      refine same _ (fun hin ⟨ab, hab, hab1, hab2⟩ ↦ ?_) fun hin ↦ hitLow 0 (by decide) ?_
      · rw [List.mem_singleton] at hab
        subst hab
        have hs := (frame_off_iff hF (o := o + i) (n := 1) (by omega) hin).mp (by
          rw [slot_add_eq]; simp [InRange])
        dsimp only at hab1 hab2
        omega
      · rw [add_ofNat_zero]
        exact eq_of_inRange_one hin ▸ hl
    · refine ⟨?_, fun _ ↦ ?_⟩
      · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega)
          (wroteAt_get wit)) (by show (BitVec.ofNat 64 1).toNat < 256; decide)
        rw [add_ofNat_zero] at this
        exact this
      · have := frame_write hm hb20 (o := 8) (by omega) (wroteAt_get w8)
        rwa [show (Sym.bin .add .W64 (.reg .rax) (.label inTaskDtpoff)).eval env2 = it by
          show BinOp.apply .add .W64 (reg st2.data .rax) (Kraken.label! inTaskDtpoff).toBitVec = it
          rw [hrax2', add_apply]
          rfl] at this
    · simp only [or_false, not_or] at hq
      obtain ⟨hqf, hqit⟩ := hq
      exact same q (fun hin hP ↦ hqf (frameW_of_off hF hin (Tbl.xor_xpost_sub _ hP))) hqit
    · show reg d .r15 = _ ∧ _
      exact ⟨(hm.regs .r15 _ h15').trans hr15, hn64⟩
  obtain ⟨f0c, f0r, f1c, f1r, ⟨f2c, f2s, f2p⟩, ⟨f3c, f3s, f3p⟩, f4c, f4c', f4s, f4p⟩ := Tbl.xpost_ok
  refine walk_then hp Tbl.wXpost hwf2 ⟨retOk_of_noRet f0r, retOk_of_noRet f1r,
    retOk_of_noRet (by rw [f2s]; rfl), retOk_of_noRet (by rw [f3s]; rfl), retOk_of_noRet (by rw [f4s]; rfl),
    trivial⟩ hpc2 hm2 ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs f0c
    rw [c_it] at hc1
    cases hc1
  · rintro st' ⟨-, hcs, -⟩
    have hc1 := condsOk_get hcs f1c
    rw [c_topo] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f2c
    rw [f2s] at hpc'
    rw [c_n] at hc1
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := post hm' f2p
    exact .done _ ⟨σ', d2, hxc, hrs2, .inr ⟨hpc', .inl (of_decide_eq_true hc1), ⟨g0, g1, g2, g3, g4, g5⟩, g6⟩⟩
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f3c
    rw [f3s] at hpc'
    rw [c_T] at hc1
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := post hm' f3p
    exact .done _ ⟨σ', d2, hxc, hrs2,
      .inr ⟨hpc', .inr (by have := of_decide_eq_true hc1; omega), ⟨g0, g1, g2, g3, g4, g5⟩, g6⟩⟩
  · rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    have hc1 := condsOk_get hcs f4c
    have hc2 := condsOk_get hcs f4c'
    rw [f4s] at hpc'
    rw [c_T] at hc1
    rw [c_n] at hc2
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := post hm' f4p
    exact .done _ ⟨σ', d2, hxc, hrs2, .inl ⟨hpc', by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega, ⟨g0, g1, g2, g3, g4, g5⟩, g6⟩⟩

/-- **`XOR`'s job published, from the job's start** (`PStart`, memory `d` where the resize's `RsRt`
holds at `σ`, the pool's memory `Kp` as at the entry and live): `__tls_get_addr` called (`XCall`, to
the memory `d2` and the runtime's state `σ'`), then `drain(p')` called with its precondition (`PCall`)
or the inline path (`PInline`), from `d2`; the publication after the call changes `d2` only in
`pubW`: in no live block but the pool's memory, and below `F + 168` only in the frame's words it
writes and the futex wake's stack. -/
theorem xpublish_at {kp kw : Nat} (hpp : Placed Tbl.xor.pseg kp) (hpw : Placed Tbl.xor.wseg kw)
    {rt : Runtime} {S Sw Sd : Nat} {tb : BitVec 64} (htls : TlsGetAddrSpec rt Sw tb)
    (hplt : PltJmp "__tls_get_addr") {m0 : MachineData} {K Kp : BitVec 64 → Prop} {F hb cell : BitVec 64}
    {T w0 n C : Nat} {σ0 σ : RtState} (hy : RHyp S F K hb)
    (he : PubEntry .xor S Sw Sd F (xorIt tb) cell T w0 σ0 K Kp m0.dmem) (hx : XTls K m0.dmem)
    (hwake : FutexWakeSpec Sw) {dp : BitVec 64} {st : MachineState}
    (hrs : RsRt rt S m0 F K hb σ st.data.dmem)
    (hkp : ∀ q, Kp q → st.data.dmem.get? q = m0.dmem.get? q ∧ InLive σ q ∧ ¬ low F S q)
    (hst : PStart .xor kp F (xorIt tb) n C dp st.data.dmem st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σ' d2, XCall F Sw σ σ' st.data.dmem d2 ∧
      RsRt rt S m0 F K hb σ' d2 ∧
      ((∃ p' wp, 2 ≤ T ∧ (∀ q, pubW .xor F Sw (xorIt tb) p' wp T d2 q → (¬ InLive σ' q ∨ Kp q) ∧
          (low F S q → frameW .xor F q ∨ wakeSt F Sw q)) ∧
        PCall .xor kp Sd rt σ' F (xorIt tb) cell n C dp p' wp T w0 Sw d2 st' ∧ PoolAt p' wp T d2) ∨
        PInline .xor F (xorIt tb) n C dp T d2 st')) st := by
  refine Eventually.bind (xpub_head hpp htls hplt hy he hx hrs hst) fun st1 ⟨σ', d2, hxc, hrs2, h1⟩ ↦ ?_
  have main : Eventually (step1 Host.exe) (fun st' ↦ (∃ p' wp, 2 ≤ T ∧ (∀ q, pubW .xor F Sw (xorIt tb) p' wp T d2 q →
      (¬ InLive σ' q ∨ Kp q) ∧ (low F S q → frameW .xor F q ∨ wakeSt F Sw q)) ∧
      PCall .xor kp Sd rt σ' F (xorIt tb) cell n C dp p' wp T w0 Sw d2 st' ∧ PoolAt p' wp T d2) ∨
      PInline .xor F (xorIt tb) n C dp T d2 st') st1 := by
    rcases h1 with h1 | h1
    · have hy' := he.phyp hy hrs2
      -- The pool's memory after the call: as at the entry, live.
      have hkp2 : ∀ q, Kp q → d2.get? q = m0.dmem.get? q ∧ InLive σ' q ∧ ¬ low F S q := fun q hq ↦ by
        obtain ⟨h1', h2', h3'⟩ := hkp q hq
        obtain ⟨e, hl'⟩ := XCall.keepLive hrs hy.frame he.sw hxc h2' h3'
        exact ⟨e.trans h1', hl', h3'⟩
      obtain ⟨p', wp, hpp', hpK⟩ := he.ppool hrs2 hkp2 h1.2.2.1
      have hk : ∀ q, K q → (¬ InLive σ' q ∨ Kp q) ∧ (low F S q → frameW .xor F q ∨ wakeSt F Sw q) :=
        fun q hq ↦ ⟨.inl (hrs2.keep q hq).2.2.2, fun hl ↦ absurd hl (hy.keepLow q hq)⟩
      have hkP : ∀ q, Kp q → (¬ InLive σ' q ∨ Kp q) ∧ (low F S q → frameW .xor F q ∨ wakeSt F Sw q) :=
        fun q hq ↦ ⟨.inr hq, fun hl ↦ absurd hl (hkp q hq).2.2⟩
      have hoff : ∀ q, pubW .xor F Sw (xorIt tb) p' wp T d2 q → (¬ InLive σ' q ∨ Kp q) ∧
          (low F S q → frameW .xor F q ∨ wakeSt F Sw q) := by
        intro q hq
        rcases hq with h | h | h | ⟨i, hi, ho, hin⟩ | h
        · exact ⟨.inl fun hl ↦ (hrs2.lowOk q (frameW_low hy.frame h)).2.2 hl, fun _ ↦ .inl h⟩
        · exact hk q (he.pubK q (.inr (.inl h)))
        · exact hkP q (hpK q ⟨h1.2.2.1, .inl h⟩)
        · exact hkP q (hpK q ⟨h1.2.2.1, .inr (.inr ⟨i, hi, ho, hin⟩)⟩)
        · exact ⟨.inl fun hl ↦ (hrs2.lowOk q (wakeSt_low hy.frame he.sw h)).2.2 hl, fun _ ↦ .inr h⟩
      exact Eventually.mono (pub_pool .xor hpp hpw hy' hpp' hwake h1) fun st' h' ↦
        .inl ⟨p', wp, h1.2.2.1, hoff, h'.1, hpp'.pre.pool⟩
    · exact .done _ (.inr h1)
  exact Eventually.mono main fun st' h' ↦ ⟨σ', d2, hxc, hrs2, h'⟩

end

end

end

end ProverX64V3Clmul.Trace.Append
