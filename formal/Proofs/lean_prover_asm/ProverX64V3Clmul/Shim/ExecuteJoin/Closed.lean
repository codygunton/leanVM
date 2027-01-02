import ProverX64V3Clmul.Shim.ExecuteJoin.Return
import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Heavy

/-!
# The end statement of `leanvm_prover_execute` holds, from the return of the entry

`inv_start`, `inv_step`, `legal_of`: the invariant of the process that the text asks for (`Inv`: the C library's state, and the state that an earlier call leaves) holds at the start, the caller's steps keep it, and from it a proper call is a legal one for the join.
**`executeCorrect_of`**: so the text holds, from `FirstReturn`.
-/

namespace ProverAsm.Statement.Closed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (Trace)
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

section
variable [Host] {p : Thread} {σ σ' : RtState} {K K' : BitVec 64 → Prop} {m m' : MachineData}

open ProverAsm.Contract.Prove
open ProverX64V3Clmul.Execute.ExecOnce (KeptByte KeptState execImage ExecOnlyAt ObjectsAt execOnly_objects)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)

omit [Host] in
private theorem prove_pinned : proveImageAll.Sub pinnedImage := Image.sub_add_left _ _

omit [Host] in
private theorem only_pinned : execOnly.Sub pinnedImage := ProverX64V3Clmul.Execute.ExecOnce.execOnly_sub_entry

omit [Host] in
private theorem exec_pinned : execImage.Sub pinnedImage where
  tables _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.tables (prove_sub_all.tables h)) fun h ↦ only_pinned.tables h
  parts _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.parts (prove_sub_all.parts h)) fun h ↦ only_pinned.parts h
  reads _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.reads (prove_sub_all.reads h)) fun h ↦ only_pinned.reads h
  aligns _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.aligns (prove_sub_all.aligns h)) fun h ↦ only_pinned.aligns h
  slots _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.slots (prove_sub_all.slots h)) fun h ↦ only_pinned.slots h
  jumps _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.jumps (prove_sub_all.jumps h)) fun h ↦ only_pinned.jumps h
  got _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.got (prove_sub_all.got h)) fun h ↦ only_pinned.got h
  weak _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.weak (prove_sub_all.weak h)) fun h ↦ only_pinned.weak h
  tls _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.tls (prove_sub_all.tls h)) fun h ↦ only_pinned.tls h
  statics _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.statics (prove_sub_all.statics h)) fun h ↦ only_pinned.statics h
  onces _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.onces (prove_sub_all.onces h)) fun h ↦ only_pinned.onces h
  locals _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.locals (prove_sub_all.locals h)) fun h ↦ only_pinned.locals h
  groups _ h := (List.mem_append.1 h).elim (fun h ↦ prove_pinned.groups (prove_sub_all.groups h)) fun h ↦ only_pinned.groups h

/-- The bytes that the join speaks of: what the process keeps, the executor's constants, and the GOT slots of the C library's functions. -/
def Bytes (tb : BitVec 64) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (q : BitVec 64) : Prop := KeptByte σ tb M t q ∨ InRegions execOnly.readOnly q ∨ ¬ GotApart q 1

/-- **The invariant**: the C library's state, and the state that an earlier call leaves, in the bytes `K`. -/
def Inv (p : Thread) (σ : RtState) (K : BitVec 64 → Prop) (m : MachineData) : Prop :=
  RtAt p.rt σ m.dmem ∧ ∃ M t, KeptState σ p.tb p.off M t m ∧ ∀ q, Bytes p.tb σ M t q → K q

private theorem ro {r : BitVec 64 × Nat} (h : r ∈ execOnly.readOnly) : r ∈ execOnly.fixed := List.mem_append_left _ h

omit [Host] in
private theorem self_range (q : BitVec 64) : InRange q 1 q := by
  unfold InRange
  simp

private theorem image_file {q : BitVec 64} (h : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb) q) : InRegions (imageRegions pinnedImage p.tb) q :=
  let ⟨r, hr, hq⟩ := h
  ⟨r, (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (prove_pinned.all hr)) fun hr ↦ List.mem_append_right _ (prove_pinned.cells p.tb hr), hq⟩

private theorem only_file {q : BitVec 64} (h : InRegions execOnly.readOnly q) : InRegions (imageRegions pinnedImage p.tb) q :=
  let ⟨r, hr, hq⟩ := h
  ⟨r, List.mem_append_left _ (only_pinned.all (List.mem_append_left _ (ro hr))), hq⟩

/-- **The state at the start has the invariant.** -/
theorem inv_start (L : Placement p) (h : Started p σ m) : Inv p σ p.file m := by
  let m1 : MachineData := { m with regs := (m.regs.set64 .rsi (BitVec.ofNat 64 (2 ^ 62))).set64 .rsp (BitVec.ofNat 64 (2 ^ 62)) }
  have e1 : reg m1 .rsi = BitVec.ofNat 64 (2 ^ 62) := rfl
  have e2 : rspOf m1 = BitVec.ofNat 64 (2 ^ 62) := rfl
  have hole : ∀ q : BitVec 64, InRange (BitVec.ofNat 64 (2 ^ 62)) 32 q → InHole q := fun q hq ↦ by
    unfold InRange at hq
    unfold InHole
    bv_omega
  have key : ∀ r ∈ imageRegions pinnedImage p.tb, Mapped m1.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ 0 0 (fun _ ↦ False) 0 0 m1 q := fun r hr ↦
    ⟨h.there r hr, fun q hq ↦ ⟨(h.apart q ⟨r, hr, hq⟩).1, (h.apart q ⟨r, hr, hq⟩).2, by
      have hn : ¬ InHole q := hole_isSome h.hole (ProverAsm.Runtime.BarFix.mapped (h.there r hr) hq)
      rintro (hx | hx | hx | hx)
      · exact hx
      · exact hn (hole q (e1 ▸ hx))
      · simp [InRange] at hx
      · unfold scratchRet at hx
        rw [e2] at hx
        exact hn (hole q (by unfold InRange at hx ⊢; simp at hx ⊢; omega))⟩⟩
  have I : LoadedImage pinnedImage σ p.tb p.off 0 0 (fun _ ↦ False) 0 0 m1 := {
    link := L.link.link
    file := h.file
    loader := ⟨h.loader.got, h.loader.weak, h.loader.tls, h.loader.scratch, h.loader.cxa⟩
    held := {
      held := fun r hr ↦ key r (List.mem_append_left _ hr)
      cells := fun r hr ↦ key r (List.mem_append_right _ hr)
      cellsNoWrap := L.link.cellsNoWrap
      cellsGot := L.link.cellsGot
      cellsOff := L.link.cellsOff
      cellsApart := L.link.cellsApart }
    first := h.fresh }
  have J := I.mono prove_pinned
  have X : ExecOnlyAt σ p.tb 0 0 (fun _ ↦ False) 0 0 m1 := .of_callImage I.callImage (prove_sub_all.trans prove_pinned) only_pinned
  have rc := readyCall_first J h.thread
  have offF : ∀ {q}, InRegions execOnly.readOnly q → ¬ SrcByte σ m q := fun {q} ⟨r, hr, hq⟩ hx ↦ by
    obtain ⟨h1, h2⟩ := X.held r hr
    rcases hx with hx | hx | ⟨b, hb, hx⟩
    · exact (h2 q hq).1 hx
    · exact ProverAsm.Runtime.not_none_of_some (ProverAsm.Runtime.BarFix.mapped h1 hq) hx
    · exact (h2 q hq).2.1 b hb hx
  have ho : ∀ q, OwnThread p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off q → InRegions (proveImageAll.cells p.tb) q := fun q hq ↦
    let ⟨c, hc, hin⟩ := ownThread_cell proveImageAll_statics h.loader.scratch hq
    ⟨c, hc, hin⟩
  refine ⟨h.library, _, none, {
    ready := rc.toReadyState
    safe := ownThread_safe J proveImageAll_statics
    map := fun _ hp ↦ (ownThread_off J proveImageAll_statics hp).1
    image := fun r hr ↦ by
      have hr' : r ∈ imageRegions pinnedImage p.tb := (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (prove_pinned.all hr)) fun hr ↦ List.mem_append_right _ (prove_pinned.cells p.tb hr)
      exact ⟨h.there r hr', fun q hq ↦ h.apart q ⟨r, hr', hq⟩⟩
    hole := h.hole
    file := J.file
    loader := ⟨J.loader.got, J.loader.weak, J.loader.tls, J.loader.scratch, J.loader.cxa⟩
    execFile := X.file
    table := rc.table
    tableApart := rc.tableApart
    keys := keys_off_first J
    objects := ⟨X.first_off (proveImage_statics) h.loader.scratch, fun q hq hx ↦ offF hx hq⟩ }, fun q hq ↦ ?_⟩
  have tab : ∀ {q}, TableMem none q → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb) q := fun hq ↦ by
    rcases table_facts rc.table hq with ⟨r, hr, hq⟩ | ⟨b, hb, hx⟩
    · exact ⟨r, by simp only [List.mem_append] at hr ⊢; tauto, hq⟩
    · rcases hq with hq | ⟨g, hg, -⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ready_listed.2.2.2.2.1, rfl⟩)), hq⟩
      · exact nomatch hg
  have own : ∀ {q}, (OwnThread p.tb (p.tb + addrOf workerIdDtpoffLabel) p.off q ∨ TableMem none q) → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb) q := fun hq ↦
    hq.elim (fun hq ↦ let ⟨r, hr, hx⟩ := ho _ hq; ⟨r, List.mem_append_right _ hr, hx⟩) tab
  rcases hq with (hq | hq) | hq | hq
  · rcases hq with hq | ⟨b, hb, ⟨q', hq', hin⟩, -⟩
    · exact .inl (image_file (own hq))
    · exact absurd hin ((h.apart q' (image_file (own hq'))).2 b hb)
  · exact .inl (image_file hq)
  · exact .inl (only_file hq)
  · exact .inr hq

/-- **The caller's steps keep it.** -/
theorem inv_step (h : Inv p σ K m) (s : Between p K σ m σ' m') : Inv p σ' K m' := by
  obtain ⟨hr, M, t, hk, hK⟩ := h
  have Q := s.quiet
  have sub : ∀ q, (KeptByte σ p.tb M t q ∨ InRegions execOnly.readOnly q) → K q := fun q hq ↦ hK q (hq.imp_right .inl)
  obtain ⟨t', h1, h2⟩ := hk.keep (rt := p.rt) hr.2.1 hr.2.2 ⟨Q.part sub, s.hole, s.library⟩
  exact ⟨s.library, M, t', h1, fun q hq ↦ hK q (hq.imp_left (h2 q))⟩

/-- **A proper call is a legal one** for the join. -/
theorem legal_of (L : Placement p) (B : Library p) {a : Args} (h : Inv p σ K m) (C : Proper p K σ a m) :
    ∃ c : Call, c.Legal ∧ c.m = m ∧ c.rt = p.rt ∧ c.σ = σ ∧ c.x = a.x ∧ c.buf = a.buf ∧ c.cap = a.cap ∧ c.n = a.n ∧ c.tb = p.tb ∧ c.off = p.off ∧ c.Sw = p.Sw ∧ (∀ q, Bytes c.tb c.σ c.M c.t q → K q) ∧ ∀ q, c.pool.mem c.σ c.m.dmem q → c.M q := by
  obtain ⟨hr, M, t, hk, hK⟩ := h
  obtain ⟨P, hP, hPM⟩ := hk.ready.poolSt
  have cb : ∀ {q}, CallByte a.n 8 (InMem a.R m.dmem) a.buf a.cap m q → ¬ σ.own q ∧ ¬ Bytes p.tb σ M t q := fun hq ↦
    have h := C.own _ (hq.imp_left And.left)
    ⟨h.1, fun hx ↦ h.2 (hK _ hx)⟩
  have got : ∀ {q}, CallByte a.n 8 (InMem a.R m.dmem) a.buf a.cap m q → GotApart q 1 := fun hq ↦ by
    by_contra hn
    exact (cb hq).2 (.inr (.inr hn))
  have key : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells p.tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ a.n 8 (InMem a.R m.dmem) a.buf a.cap m q := fun r hr' ↦
    ⟨(hk.image r hr').1, fun q hq ↦ ⟨((hk.image r hr').2 q hq).1, ((hk.image r hr').2 q hq).2, fun hx ↦ (cb hx).2 (.inl (.inr ⟨r, hr', hq⟩))⟩⟩
  have I : CallImage proveImageAll σ p.tb p.off a.n 8 (InMem a.R m.dmem) a.buf a.cap m := ⟨L.link.link.of_sub prove_pinned, hk.file, hk.loader, {
      held := fun r hr ↦ key r (List.mem_append_left _ hr)
      cells := fun r hr ↦ key r (List.mem_append_right _ hr)
      cellsNoWrap := (L.link.of_sub prove_pinned).cellsNoWrap
      cellsGot := (L.link.of_sub prove_pinned).cellsGot
      cellsOff := (L.link.of_sub prove_pinned).cellsOff
      cellsApart := (L.link.of_sub prove_pinned).cellsApart }⟩
  have X : ExecOnlyAt σ p.tb a.n 8 (InMem a.R m.dmem) a.buf a.cap m := {
    file := hk.execFile
    align := fun a ha ↦ L.link.link.align a (only_pinned.aligns ha)
    noWrap := fun r hr ↦ L.link.link.noWrap r (only_pinned.all (List.mem_append_left _ (ro hr)))
    got := fun r hr ↦ L.link.link.got r (only_pinned.all (List.mem_append_left _ (ro hr)))
    held := fun r hr ↦ ⟨fun i hi ↦ by
      by_contra hn
      exact hk.objects.2 _ (.inr (.inl (by simpa using hn))) ⟨r, hr, inRange_offset hi⟩, fun q hq ↦
      have hx : InRegions execOnly.readOnly q := ⟨r, hr, hq⟩
      ⟨fun h ↦ hk.objects.2 q (.inl h) hx, fun b hb h ↦ hk.objects.2 q (.inr (.inr ⟨b, hb, h⟩)) hx, fun h ↦ (cb h).2 (.inr (.inl hx))⟩⟩
    off := fun r hr w hw q hq hx ↦ (List.mem_append.1 hw).elim
      (fun hw ↦ L.link.link.off r (only_pinned.fixed (ro hr)) w ((prove_sub_all.trans prove_pinned).writable hw) q hq hx)
      fun hw ↦ L.link.cellsOff r (List.mem_append_left _ (only_pinned.fixed (ro hr))) w ((prove_sub_all.trans prove_pinned).cells p.tb hw) q hq hx
    gotOff := fun r hr l hl ↦ L.link.link.gotOff r (List.mem_append_left _ (only_pinned.readOnly hr)) l (append_sub (prove_sub_all.trans prove_pinned).got (prove_sub_all.trans prove_pinned).weak hl)
    tlsOff := fun l hl r hr ↦ L.link.link.tlsOff l ((prove_sub_all.trans prove_pinned).tls hl) r (only_pinned.readOnly hr) }
  have stk : ∀ {q}, scratchRet m a.n q → CallByte a.n 8 (InMem a.R m.dmem) a.buf a.cap m q := fun hq ↦ .inr (.inr (.inr hq))
  refine ⟨⟨a.n, p.Sw, a.x, InMem a.R m.dmem, a.buf, a.cap, m, p.rt, σ, p.tb, p.off, M, t, P⟩, {
    valid := C.valid
    input := inputAt_mapped C.input
    output := C.output
    width := C.width
    align := C.align
    df := C.flag
    areas := fun q hq ↦ ⟨(C.apart.1 q hq.1).1, (C.apart.1 q hq.1).2.1, (C.apart.1 q hq.1).2.2, (cb (.inl hq)).1⟩
    out := fun q hq ↦ ⟨(C.apart.2.1 q hq).1, (C.apart.2.1 q hq).2, (cb (.inr (.inl hq))).1⟩
    buffer := fun q hq ↦ ⟨C.apart.2.2 q hq, (cb (.inr (.inr (.inl hq)))).1⟩
    outWrap := C.wrap
    got := fun q hq ↦ got (hq.imp_right fun h ↦ h.imp_right .inl)
    live := C.heap
    apart := fun q hq hx ↦ (cb hq).2 (.inl hx)
    inputMapped := fun _ hq ↦ hq.2
    inputHole := fun _ hq ↦ hole_isSome hk.hole hq.2
    room := by
      obtain ⟨h1, h2⟩ := C.room
      refine ⟨?_, ?_, h2⟩
      · refine Nat.le_trans ?_ h1
        show p.rt.budget + 10608 + ProverX64V3Clmul.Shim.Start.fsz + ProverX64V3Clmul.Shim.ExecuteJoin.entryFrame ≤ p.rt.budget + 32768
        have : 10608 + ProverX64V3Clmul.Shim.Start.fsz + ProverX64V3Clmul.Shim.ExecuteJoin.entryFrame ≤ 32768 := by decide
        omega
      · refine Nat.le_trans ?_ (Nat.le_add_right a.n _)
        refine Nat.le_trans ?_ h1
        have : 6128 + ProverX64V3Clmul.Execute.SegRun.workerFrame + drainFrame + 232 + ProverX64V3Clmul.Execute.ExecOnce.segRunFrame + ProverX64V3Clmul.Execute.ExecOnce.frameSize + 672 + ProverX64V3Clmul.Shim.ExecuteJoin.coreFrame +
          ProverX64V3Clmul.Shim.ExecuteJoin.entryFrame ≤ 32768 := by decide
        show p.rt.budget + 6128 + _ + _ + 232 + _ + _ + 672 + _ + _ ≤ _
        omega
    run := ⟨C.stack, hr.1, hr.2.1, fun q hq ↦ (cb (stk hq)).1, hr.2.2, fun l hl i hi hq ↦ got (stk hq) l hl i hi (self_range _)⟩
    kept := hk
    pool := hP
    contracts := B.contracts
    library := B.flag
    profile := B.profile
    image := I
    execOnly := X
    link := L.link.of_sub exec_pinned
    execLink := ⟨L.link.path, L.aligned, Nat.pos_of_ne_zero fun h ↦ L.positive _ (by simp) (BitVec.eq_of_toNat_eq h)⟩
    tables := L.positive _ (by simp)
    mask := (hk.file.table (".LCPI1124_0", ProverAsm.Runtime.Hrk.pathMask) (by decide +kernel)).1
    fits := C.hints
    outside := C.outside
    thread := C.thread
    back := C.back }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hK, hPM⟩

/-- The memory that an earlier call keeps, with its blocks, is kept memory. -/
private theorem shared_kept {c : Call} (hc : c.Legal) {q : BitVec 64} (hq : HeldMem c.σ (sharedMem c.tb c.M c.t) q) : KeptByte c.σ c.tb c.M c.t q := by
  have stat : ∀ {q}, StatByte c.tb q → InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb) q := fun hq ↦
    let ⟨r, hm, hx⟩ := stat_image hq
    ⟨r, by simp only [List.mem_append] at hm ⊢; tauto, hx⟩
  rcases hq with (hq | hq) | ⟨b, hb, ⟨q', hq', hin⟩, hx⟩
  · rcases hq with hq | hq
    · exact .inl (.inl (.inl hq))
    · exact .inr (stat hq)
  · exact .inl (.inl (.inr hq))
  · rcases hq' with (hq' | hq') | hq'
    · exact .inl (.inr ⟨b, hb, ⟨q', .inl hq', hin⟩, hx⟩)
    · obtain ⟨r, hr, hr'⟩ := stat hq'
      exact absurd hin (((hc.kept.image r hr).2 q' hr').2 b hb)
    · exact .inl (.inr ⟨b, hb, ⟨q', .inr hq', hin⟩, hx⟩)

/-- The frame of the join is in the frame of the text. -/
private theorem frame_kept {c : Call} (hc : c.Legal) (h : ∀ q, c.pool.mem c.σ c.m.dmem q → c.M q) {q : BitVec 64} (hq : ReturnW c.σ c.tb c.pool c.m.dmem q ∨ HeldMem c.σ (sharedMem c.tb c.M c.t) q) : KeptByte c.σ c.tb c.M c.t q := by
  rcases hq with (⟨r, hr, hq⟩ | ⟨r, hr, hq⟩ | hq) | hq
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, proveImageAll_return.statics l hl, rfl⟩)), hq⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    exact .inr ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, proveImageAll_return.locals l hl, rfl⟩), hq⟩
  · exact .inl (.inl (.inl (h q hq)))
  · exact shared_kept hc hq

end

/-- **The end statement holds**, from the first return of the entry. -/
theorem executeCorrect_of (h : ∀ [Host], ProverX64V3Clmul.Shim.ExecuteJoin.FirstReturn) : ExecuteCorrect := by
  intro _ p hl L B
  refine ⟨Inv p, fun σ m ↦ inv_start L, fun σ K m σ' m' ↦ inv_step, fun σ K m a hI C r e hr h0 hH ↦ ?_⟩
  obtain ⟨c, hc, rfl, hrt, rfl, hx, hbuf, hcap, hn, htb, hoff, hSw, hK, hP⟩ := legal_of L B hI C
  have placed : ProverX64V3Clmul.Shim.ExecuteJoin.AllPlaced := ⟨fun f hf ↦ hl f (List.mem_append_left _ hf), fun f hf ↦ hl f (List.mem_append_right _ hf)⟩
  have out : ProverX64V3Clmul.Shim.ExecuteJoin.AtExit c r anyAnswer e := {
    contracts := by
      have L1 := @Library.contracts (Frozen.P08.exitHost [retOf c.m]) p hH.library
      have e1 : @addrOf (@instLabelsOfHost (Frozen.P08.exitHost [retOf c.m])) workerIdDtpoffLabel = addrOf workerIdDtpoffLabel := by rw [mask_inst]
      rw [e1] at L1
      unfold ProverX64V3Clmul.Shim.ExecuteJoin.Call.cell
      rw [hrt, htb, hoff, hSw]
      exact L1
    library := by rw [hrt, htb, hoff]; exact @Library.flag (Frozen.P08.exitHost [retOf c.m]) p hH.library
    profile := by rw [hrt]; exact @Library.profile (Frozen.P08.exitHost [retOf c.m]) p hH.library
    random := by rw [hrt]; exact hH.random }
  obtain ⟨j, hj, h1 | ⟨h1, h3, h5, -, h4⟩⟩ := h c placed hc r anyAnswer e hr out h0
  · exact ⟨j, hj, .inl h1⟩
  obtain ⟨σ', M', t', k⟩ := h4.kept
  have free : ∀ {q}, ProverX64V3Clmul.Shim.ExecuteJoin.Free c q → K q ∨ c.σ.own q ∨ (c.m.dmem.get? q).isNone := fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (hK _ (.inl (.inl hq)))
  have free' : ∀ {q}, ProverX64V3Clmul.Shim.ExecuteJoin.Free c q → c.σ.own q ∨ K q ∨ (c.m.dmem.get? q).isNone := fun hq ↦ or_left_comm.1 (free hq)
  refine ⟨j, hj, .inr ⟨Bytes c.tb σ' M' t', σ', ?_, ?_⟩⟩
  · exact {
      back := h1
      outcome := by rw [← hx, ← hbuf, ← hcap]; exact h3
      refused := h5
      saved := h4.saved
      flag := h4.df
      memory := fun q hq ↦ h4.frame q fun hx ↦ hq (by
        rw [← hbuf, ← hcap, ← hn]
        rcases hx with hx | hx | hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inr (.inr (.inl (hK _ (.inl (frame_kept hc hP hx))))))
        · exact .inr (.inr (.inr (.inr hx))))
      mapped := fun q h1 h2 h3 ↦ h4.mapped q h1 h2 (fun hx ↦ h3 (hK _ (.inl (.inl (.inl (.inl (hP q hx))))))) fun hx ↦ h3 (hK _ (.inl (shared_kept hc hx)))
      kept := fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact (k.grow q hq).elim (fun hq ↦ .inl (hK _ (.inl hq))) free
        · exact .inl (hK _ (.inr (.inl hq)))
        · exact .inl (hK _ (.inr (.inr hq)))
      heap := fun b hb ↦ by
        by_cases hm : Meets (fun p ↦ c.M p ∨ ProverX64V3Clmul.Hints.TableMem c.t p) b
        · obtain ⟨q, hq, hin⟩ := hm
          exact .inl ⟨q, hin, hK _ (.inl (.inl (.inl hq)))⟩
        · exact .inr (k.blocks b hb hm).1
      own := fun q hq ↦ free' (k.own q hq)
      blocks := fun b hb ↦ (k.fresh b hb).imp_right fun h q hq ↦ free' (h q hq)
      library := hrt ▸ k.run
      hole := k.state.hole
      apart := fun q hq hx ↦ by
        have hq : (ProverX64V3Clmul.Execute.ExecOnce.KeptByte σ' c.tb M' t' q ∨ InRegions execOnly.readOnly q) ∨ ¬ GotApart q 1 := or_assoc.2 hq
        rcases hq with hq | hq
        · exact (k.state.kept k.run.2.1 hq).2 hx
        · refine hq fun l hl i hi hin ↦ (k.run.2.2.1 l hl).2.2 i hi ?_
          rwa [ProverAsm.Runtime.BarFix.one hin] }
  · exact ⟨hrt ▸ k.run, M', t', by rw [← htb, ← hoff]; exact k.state, fun q hq ↦ by rw [htb]; exact hq⟩

end ProverAsm.Statement.Closed

#guard_axioms ProverAsm.Statement.Closed.executeCorrect_of
