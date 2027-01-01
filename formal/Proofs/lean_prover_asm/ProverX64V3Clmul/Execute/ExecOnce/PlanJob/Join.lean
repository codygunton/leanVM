module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Inline
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.LockJob
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch at the real runtime (244 to 381)

- `At378`: before the clear of `IN_TASK`; `site_378` from the pool's site, `lone_378` from the closure's run on the caller's thread;
- `names_in`: the names' bytes are the program's;
- `plan_inline_pool`, **`plan_ready_pool`**: from 371 or the lock to 381, where `POOL` stays as it is;
- **`plan_381`**: from 244 to 381 with `JobDone`, or to a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.DispKit (isNone_of_kept SetupStops)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK initKr)

@[expose] public section

/-- **Before the clear of `IN_TASK`** (378), from the head `d1`. -/
structure At378 [Host] (k : Nat) (c : Call) (tb : BitVec 64) (d1 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 378)
  rsp : rspOf st.data = siteF c
  df : st.data.df = false
  regs : ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st.data x = reg d1 x
  stk : ∀ q, OnStk c q → (st.data.dmem.get? q).isSome
  slot : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 16) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  it : (st.data.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome

/-- **The dispatch's end** (381), from the point `d0` at 244: the setups, then the job. -/
structure At381 [Host] (k : Nat) (rt : Runtime) (c : Call) (tb : BitVec 64) (off : Nat) (V : ExecVocab) (e : PlanEnv) (ls : List (List RHint × Nat))
    (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 381)
  rsp : rspOf st.data = siteF c
  df : st.data.df = false
  regs : ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st.data x = reg d0 x
  done : ∃ r1 H1 d1 T Fd Nm r2 H2 bs ph, Entered rt c tb off V r H d0 r1 H1 d1 T ∧ (∀ q, Nm q → R q) ∧
    JobDone rt c V Fd (e.Slots 0 e.tasks) Nm e.tasks e.slot (fun t ↦ numberTask (taskHints ls t)) r1 H1 d1 r2 H2 bs ph st.data

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {r1 : RtState} {H1 : BitVec 64 → Prop}
  {d1 : MachineData}

/-- **The kit's frame.** -/
theorem frame_ok (he : Entry c) (hS : 8 ≤ c.S) (R : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r1 H1 d1.dmem) {d : DataMem} (hd : ∀ q, OnStk c q → (d.get? q).isSome) :
    NoWrap (c.fr.base - 8#64) 2912 ∧ Mapped d (c.fr.base - 8#64) 2912 ∧ ¬ InRange (c.fr.base - 8#64) 2912 (tb + addrOf inTaskDtpoffLabel) := by
  obtain ⟨h1, h2, h3⟩ := base_nums he
  obtain ⟨h4, -⟩ := kit_base he hS
  have hnw : NoWrap (c.fr.base - 8#64) 2912 := by unfold NoWrap; rw [h4]; omega
  have num : ∀ {x s y : Nat}, s + 2896 ≤ x → 8 ≤ s → x - 2904 ≤ y → y < x - 2904 + 2912 → x - (s + 2896) ≤ y ∧ y < x + 8 := by omega
  have key : ∀ q, InRange (c.fr.base - 8#64) 2912 q → OnStk c q := fun q hq ↦ by
    rw [Sym.inRange_iff hnw, h4] at hq
    exact (onStk_iff he).2 (num h2 hS hq.1 hq.2)
  refine ⟨hnw, fun i hi ↦ hd _ (key _ (ProverAsm.Runtime.inRange_add hi)), fun hq ↦ it_offstk R (key _ hq)⟩

end

/-- A task's slot is one of the plan's. -/
theorem plan_slot_in {e : PlanEnv} (h : NoWrap e.slots (56 * e.tasks)) : ∀ t < e.tasks, ∀ q, InRange (e.slot t) 56 q → e.Slots 0 e.tasks q := fun t ht q hq ↦ by
  have e1 : e.slot t = e.slot 0 + BitVec.ofNat 64 (56 * t) := by simp only [PlanEnv.slot, Nat.mul_zero, BitVec.add_zero]
  rw [e1] at hq
  have := e.slots.isLt
  unfold NoWrap at h
  exact Next.inRange_sub hq (by omega) (by omega)

section
variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off T n Sd Sc : Nat}
  {σs : RtState} {ms : MachineData} {r r1 σ1 : RtState} {H H1 M Hq : BitVec 64 → Prop} {g : Nat → BitVec 64} {st s st1 : MachineState} {d1 : MachineData} {t : Option GPowHdr}
  {p wp : BitVec 64} {sc : Scratches} {bl : List Region} {hp : Nat → BitVec 64} {l1 : Nat → BitVec 64 × Nat} {q : BitVec 64} {R : BitVec 64 → Prop} {d : DataMem}

/-- **The names' bytes are the program's.** -/
theorem names_in (he : Entry c) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N))
    (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hd : EoAgree c (eoBlks g hs bl) st.data.dmem d)
    (h : HintNames d (eoLists nc hs) (hintPtr c ctrl N) q) : R q := by
  obtain ⟨i, hi, j, hj, a, len, h1, h2, h3, h4⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h3
  have hnm := forall_lists (nc := nc) (P := fun i l ↦ ∀ j (hj : j < l.length), ∀ s, l[j].streamName = some s → ∃ p : BitVec 64,
      WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat ∧ WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + 32#64) 8 s.utf8ByteSize ∧
        ProverAsm.Model.End.ReadsIn R p s.utf8ByteSize) (fun i hi j hj s hs' ↦ by
      obtain ⟨p, w1, w2, -, -, hr⟩ := hint_name ((hint_vec hM hi).2.2.2.2 j hj) hs'
      exact ⟨p, w1, w2, hr⟩) i hi j hj x hx
  obtain ⟨p, w1, w2, hr⟩ := hnm
  have ha := hH.area i hi (by omega)
  have hnw := hH.noWrap i hi
  unfold NoWrap at hnw
  have same : ∀ o, o + 8 ≤ 40 → ∀ i' < 8, d.get? (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o + BitVec.ofNat 64 i') =
      c.m0.dmem.get? (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o + BitVec.ofNat 64 i') := fun o ho i' hi' ↦ by
    rw [addr_add, addr_add]
    have hlt : 40 * j + (o + i') < 40 * (eoLists nc hs)[i].1.length := by omega
    exact (hd.area _ _ ha _ (ProverAsm.Runtime.inRange_add hlt)).trans (area_same he (more := []) rfl rfl hA ha hlt)
  have e1 : a = p.toNat := (h1.2.symm.trans (ProverX64V3Clmul.Execute.ExecOnce.PlanJob.wordAt_move w1 fun i' hi' ↦ same 24 (by decide) i' hi').2)
  have e2 : len = x.utf8ByteSize := (h2.2.symm.trans (ProverX64V3Clmul.Execute.ExecOnce.PlanJob.wordAt_move w2 fun i' hi' ↦ same 32 (by decide) i' hi').2)
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h4
  obtain ⟨o, ho, rfl⟩ := range_exists h4
  exact hr o ho

/-- **R13 at the head** is the frame's word at 48. -/
theorem r13_word (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (hd : ∀ o, 48 ≤ o → o < 56 → d.get? (c.fr.base + BitVec.ofNat 64 o) = st.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o)) :
    BitVec.ofNat 64 (wordOf d (siteF c + BitVec.ofNat 64 40) 8) = reg st.data .r13 := by
  have hw : WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 48) 8 (nS.eval (tlsC.envAt k g st.data)).toNat := tls_word hA (v := nS) (by simp [tlsC, tlsWords])
  have e : siteF c + BitVec.ofNat 64 40 = c.fr.base + BitVec.ofNat 64 48 := addr_add _ 8 40
  rw [e, (ProverX64V3Clmul.Execute.ExecOnce.PlanJob.wordAt_move hw fun i hi ↦ ?_ : WordAt d (c.fr.base + BitVec.ofNat 64 48) 8 _).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (hA.m.regs .r13 nS rfl).symm
  · rw [addr_add]
    exact hd _ (by omega) (by omega)

/-- **From the pool's site to 378.** -/
theorem site_378 (he : Entry c) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (A : AtLock k c tb cell off σs ms n T r1 H1 d1 p wp sc M t s) (hSd : Sd + drainFrame ≤ c.S) {J Wr : BitVec 64 → Prop}
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} (hWr : ∀ q, Wr q → ¬ OnStk c q)
    (X : SiteTo site k rt T p wp cell sc (siteF c) Sd sc.lines r1 J End Wr s.data σ1 l1 st1) : At378 k c tb d1 st1 := by
  have R1 := E.real
  have hv := A.voc
  have hm := A.mem
  have hn := A.names
  have hS := A.st
  obtain ⟨i1, i2, i3⟩ := it_img R1
  have lineM : ∀ {q}, InLines sc.lines T q → H1 q := fun {q} ⟨i, hi, hq⟩ ↦
    names_held hm hn (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩))
  have nrt : ∀ {q}, (d1.dmem.get? q).isSome → ¬ r1.own q → ¬ InLines sc.lines T q → ¬ RtMem r1 T sc.lines s.data.dmem q := fun h1 h2 h3 hx ↦
    hx.elim h2 fun hx ↦ hx.elim (isNone_absurd (hS.kept _ h1)) h3
  obtain ⟨b1, b2, b3⟩ := base_nums he
  obtain ⟨n1, -, -⟩ := siteF_nums he
  have hF : frameSize = 2896 := rfl
  refine ⟨X.pc, X.rsp, X.df, fun x hx ↦ ?_, fun q hq ↦ ?_, wordAt_move hS.slot fun i hi ↦ ?_, ?_⟩
  · have hr := hS.regs
    rw [List.mem_cons, List.mem_cons, List.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (X.regs (.rbx, .kept) (by simp [site])).trans (hr .rbx (by simp [initKr]))
    · exact (X.regs (.rbp, .sav 32) (by simp [site])).trans (hr .rbp (by simp [initKr]))
    · refine (X.regs (.r13, .rel 40) (by simp [site])).trans ((r13_word hA fun o h1 h2 ↦ ?_).trans ?_)
      · exact (hS.frame o h1 (by omega)).trans (E.frame o h1 (by omega))
      · show reg st.data .r13 = d1.regs.get64 .r13
        rw [E.regs]
  · obtain ⟨a1, a2, a3, -⟩ := R1.stk q hq
    exact X.kept q (nrt a1 a2 fun hx ↦ a3 (lineM hx)) (hS.kept q a1)
  · rw [addr_add]
    have e : (c.fr.base + BitVec.ofNat 64 (16 + i)).toNat = (rspOf c.m0).toNat - 2896 + (16 + i) := by rw [toNat_add_ofNat _ _ (by omega), b1]
    have hs : OnStk c (c.fr.base + BitVec.ofNat 64 (16 + i)) := he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show 16 + i < frameSize + 8 by omega))
    obtain ⟨a1, a2, a3, -⟩ := R1.stk _ hs
    refine X.off _ (fun hx ↦ a3 (names_held hm hn (.inl ⟨A.T2, .inl hx⟩))) (fun hx ↦ ?_) (fun hx ↦ by rw [e, n1] at hx; omega) (nrt a1 a2 fun hx ↦ a3 (lineM hx)) (fun hx ↦ hWr _ hx hs) ?_
    · rcases (lateFree_held hm hn A.T2 hx).1 with hx | ⟨l, hl, hx⟩
      · exact a3 (names_held hm hn hx)
      · exact a3 ((hm _).2 (.inl (obj_held hv R1.img.loader.scratch (start_obj l hl) hx)))
    · rintro ⟨w, hw, hx⟩
      have hb : 16 ≤ w.1 ∧ w.1 + w.2 ≤ 40 := (show ∀ w ∈ site.frW, 16 ≤ w.1 ∧ w.1 + w.2 ≤ 40 by decide) w hw
      have e2 : (siteF c + BitVec.ofNat 64 w.1).toNat = (siteF c).toNat + w.1 := toNat_add_ofNat _ _ (by omega)
      rw [Sym.inRange_iff (by rw [e2]; omega), e2, e] at hx
      omega
  · refine X.kept _ (nrt i1 i2 fun hx ↦ ?_) (hS.kept _ i1)
    obtain ⟨i, hi, hx⟩ := hx
    exact stat_off_live R1 hv (.inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_self Nat.one_pos))))) _ (line_live hn hi hx) hx

/-- **The clear of `IN_TASK`.** -/
theorem clear_run (hp' : Placed code k) (he : Entry c) (hS : 8 ≤ c.S) (R1 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r1 H1 d1.dmem) (A : At378 k c tb d1 st1) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 381) ∧ rspOf st'.data = siteF c ∧ st'.data.df = false ∧
      (∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st'.data x = reg d1 x) ∧ st'.data.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 ∧
      ∀ q, q ≠ tb + addrOf inTaskDtpoffLabel → st'.data.dmem.get? q = st1.data.dmem.get? q) st1 := by
  obtain ⟨h1, h2, h3⟩ := frame_ok he hS R1 A.stk
  refine (clear_walk (B := c.fr.base - 8#64) hp' h1 h2 A.pc (A.rsp.trans (kit_rsp c).symm) A.it h3 (by rw [← kit_off c 16]; exact A.slot)).mono fun st' ⟨a1, a2, a3, a4, a5, a6⟩ ↦
    ⟨a1, a2.trans (kit_rsp c), a3.trans A.df, fun x hx ↦ (a4 x hx).trans (A.regs x hx), a5, a6⟩

/-- **From the end of code that ran alone** (378) from `m0`, whose memory is the head's walk's, to 381. -/
theorem lone_381 (hp' : Placed code k) (he : Entry c) (hS : 8 ≤ c.S) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T) {s' m0 : MachineData}
    (h : HeadS c tb d1 s') (hms : m0.dmem = s'.dmem) {x : Nat} (hr : rspOf m0 = c.fr.base + BitVec.ofNat 64 x) (hx : x ≤ 8) (hSc : Sc ≤ c.S) {e : PlanEnv}
    {ls : List (List RHint × Nat)} {Nm : BitVec 64 → Prop} {bs : List Region} {ph : Nat → PartHdr}
    (L : LoneAt rt Sc r1 (e.Slots 0 e.tasks) [] r1.live m0 σ1 bs st1.data)
    (hWH : ∀ q, e.Slots 0 e.tasks q → ¬ H1 q ∧ (m0.dmem.get? q).isSome ∧ ¬ r1.own q ∧ ¬ OnStk c q) (hNH : ∀ q, Nm q → ¬ H1 q ∧ R q)
    (hperm : bs.Perm (prevBlocks ph 0 e.tasks)) (hparts : ∀ t < e.tasks, PartIn Nm st1.data.dmem (e.slot t) (ph t) (numberTask (taskHints ls t)))
    (hslot : ∀ t < e.tasks, ∀ q, InRange (e.slot t) 56 q → e.Slots 0 e.tasks q)
    (hpc : st1.pc = Host.addrOf (k + 378)) (hrsp : rspOf st1.data = siteF c) (hdf : st1.data.df = false)
    (hrg : ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st1.data x = reg d1 x) :
    Eventually (step1 Host.exe) (fun st' ↦ At381 k rt c tb off (readyVocab tb cell off σs ms) e ls R r H st.data st' ∧ ∀ q, InPool q → st'.data.dmem.get? q = d1.dmem.get? q) st1 := by
  have R1 := E.real
  obtain ⟨i1, i2, -⟩ := it_img R1
  obtain ⟨-, -, -, a4⟩ := callee_stk (Sc := Sc) he hr hx hSc
  have hB := L.body
  have nz : ∀ {q}, (d1.dmem.get? q).isSome → ¬ r1.own q → ¬ Zone r1 [] m0 q := fun h1 h2 hz ↦
    hz.elim h2 fun hz ↦ hz.elim (fun hz ↦ isNone_absurd (h.kept _ h1) (hms ▸ hz)) fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  have kp : ∀ {q}, (d1.dmem.get? q).isSome → ¬ r1.own q → (st1.data.dmem.get? q).isSome := fun h1 h2 ↦ hB.kept _ (nz h1 h2) (by rw [hms]; exact h.kept _ h1)
  obtain ⟨b1, b2, b3⟩ := base_nums he
  have hF : frameSize = 2896 := rfl
  have A : At378 k c tb d1 st1 := by
    refine ⟨hpc, hrsp, hdf, hrg, fun q hq ↦ kp (R1.stk q hq).1 (R1.stk q hq).2.1, wordAt_move h.slot fun i hi ↦ ?_, kp i1 i2⟩
    rw [addr_add]
    have e : (c.fr.base + BitVec.ofNat 64 (16 + i)).toNat = (rspOf c.m0).toNat - 2896 + (16 + i) := by rw [toNat_add_ofNat _ _ (by omega), b1]
    have hs : OnStk c (c.fr.base + BitVec.ofNat 64 (16 + i)) := he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show 16 + i < frameSize + 8 by omega))
    refine (hB.same _ fun hx' ↦ ?_).trans (by rw [hms])
    rcases hx' with hx' | hx' | hx'
    · exact nz (R1.stk _ hs).1 (R1.stk _ hs).2.1 hx'
    · exact (hWH _ hx').2.2.2 hs
    · have := (a4 _ hx').2
      omega
  refine (clear_run hp' he hS R1 A).mono fun st' ⟨a1, a2, a3, a4', a5, a6⟩ ↦ ?_
  have J : JobDone rt c (readyVocab tb cell off σs ms) (fun _ ↦ False) (e.Slots 0 e.tasks) Nm e.tasks e.slot (fun t ↦ numberTask (taskHints ls t)) r1 H1 d1 σ1 H1 bs ph st'.data :=
    lone_done he R1 h hms (fun q hq ↦ ⟨(a4 q hq).1, by have := (a4 q hq).2; omega⟩) L (fun q hq ↦ ⟨(hWH q hq).1, (hWH q hq).2.1, (hWH q hq).2.2.1⟩) (fun q hq ↦ (hNH q hq).1)
        hperm hparts hslot a6 a5
  refine ⟨⟨a1, a2, a3, fun x hx ↦ (a4' x hx).trans ?_, ?_⟩, J.pool⟩
  · show d1.regs.get64 x = st.data.regs.get64 x
    rw [E.regs]
  · exact ⟨r1, H1, d1, T, _, Nm, σ1, H1, bs, ph, E, fun q hq ↦ (hNH q hq).2, J⟩

/-- **The inline path** (371 to 381), where `POOL` stays as it is. -/
theorem plan_inline_pool (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data) (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N))
    (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c) (hSc : Sc ≤ c.S) (hL : LoneLib rt tb)
    {stop : MachineState → Prop} (hcl : ClosFn rt Sc tb stop) (hpc : s.pc = Host.addrOf (k + 371)) (h : HeadS c tb d1 s.data) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st' ∧ ∀ q, InPool q → st'.data.dmem.get? q = d1.dmem.get? q) s := by
  have R1 := E.real
  obtain ⟨b1, b2, b3⟩ := base_nums he
  have hF : frameSize = 2896 := rfl
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hrd1 : ∀ x : Reg64, reg d1 x = reg st.data x := fun x ↦ by
    show d1.regs.get64 x = st.data.regs.get64 x
    rw [E.regs]
  have hrbx : reg s.data .rbx = BitVec.ofNat 64 (eoTasks hs) := (h.regs .rbx (by simp [initKr])).trans ((hrd1 _).trans ((hA.m.regs .rbx (.var 49) rfl).trans hP.g49))
  have hr14 : reg s.data .r14 = g 50 := (h.regs .r14 (by simp [initKr])).trans ((hrd1 _).trans (hA.m.regs .r14 (.var 50) rfl))
  have hflag : ((reg s.data .r14).toNat % 256 = 0) = ¬ eoTasks hs = 0 := propext (by
    rw [hr14]
    rcases hP.chunks with ⟨h1, -, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h3 ↦ by omega, fun h3 ↦ absurd h1 h3⟩
    · exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩)
  -- the job's memory in any memory of the head's walk
  have mem : ∀ {d : DataMem}, HeadS c tb d1 { s.data with dmem := d } → PlanMem d (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N) ∧
      (∀ q, JobRd d (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N) q → (d.get? q).isSome ∧ ¬ r1.own q ∧ (OnStk c q → c.fr.base.toNat + 48 ≤ q.toNat)) ∧
      ∀ q, HintNames d (eoLists nc hs) (hintPtr c ctrl N) q → ¬ H1 q ∧ R q := fun {d} hd ↦ by
    have ag : EoAgree c (eoBlks g hs bl) st.data.dmem d := eo_agree (s := { s with data := { s.data with dmem := d } }) he R0 E hd hHq hrt hk
    obtain ⟨m1, m2⟩ := env_mem he he2 hA hrt hH hG hro ag
    have key : ∀ q, JobRd d (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N) q →
        (d.get? q).isSome ∧ ¬ r1.own q ∧ (OnStk c q → c.fr.base.toNat + 48 ≤ q.toNat) ∧ ¬ H1 q := fun q hq ↦ by
      rcases m2 q hq with ⟨o, h1, h2, rfl⟩ | hq | ⟨a, n, ha, -, hq⟩
      · have hs : OnStk c (c.fr.base + BitVec.ofNat 64 o) := he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show o < frameSize + 8 by omega))
        obtain ⟨a1, a2, a3, -⟩ := R1.stk _ hs
        exact ⟨hd.kept _ a1, a2, fun _ ↦ by rw [toNat_add_ofNat _ _ (by omega)]; omega, a3⟩
      · obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt (mem_evBlk (pos_of_in hq)) hq
        obtain ⟨-, b2, b3, b4⟩ := quiet_byte R0 E hd a1 a2 a3 a4
        exact ⟨b2, b3, fun hx ↦ absurd hx a4, b4⟩
      · obtain ⟨a1, a2, a3, a4⟩ := area_free he hHq hrt hk ha hq
        obtain ⟨-, b2, b3, b4⟩ := quiet_byte R0 E hd a1 a2 a3 a4
        exact ⟨b2, b3, fun hx ↦ absurd hx a4, b4⟩
    exact ⟨m1, fun q hq ↦ ⟨(key q hq).1, (key q hq).2.1, (key q hq).2.2.1⟩, fun q hq ↦ ⟨(key q (.inr (.inl hq.reads))).2.2.2, names_in he hA hH hM ag hq⟩⟩
  have slots : ∀ {d : DataMem}, HeadS c tb d1 { s.data with dmem := d } → ∀ q, (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q →
      ¬ H1 q ∧ (d.get? q).isSome ∧ ¬ r1.own q ∧ ¬ OnStk c q ∧ GotApart q 1 := fun {d} hd q hq ↦ by
    have hin := slot_in hq
    obtain ⟨a1, a2, a3, a4, a5⟩ := block_free he hHq hrt (mem_chBlk (pos_of_in hin)) hin
    obtain ⟨-, b2, b3, b4⟩ := quiet_byte R0 E hd a1 a2 a3 a4
    exact ⟨b4, b2, b3, a4, a5⟩
  have hnW := (mem (d := s.data.dmem) h).1.slotsNW
  have hslot := plan_slot_in hnW
  have hframe := frame_ok he hS R1 (d := s.data.dmem) fun q hq ↦ h.kept q (R1.stk q hq).1
  refine (inl_walk (B := c.fr.base - 8#64) hp' hframe.1 hframe.2.1 hpc (h.rsp.trans (kit_rsp c).symm) h.df hrbx hflag).bind fun s1 h1 ↦ ?_
  have B8 : c.fr.base - 8#64 + 8#64 = c.fr.base := by rw [BitVec.sub_add_cancel]
  rcases h1 with A1 | ⟨hn, hpc1, hrsp1, hdf1, hmem1, hrg1⟩
  · -- the closure
    have hd1 : HeadS c tb d1 { s.data with dmem := s1.data.dmem } := by
      have so : ∀ q, ¬ (c.fr.base.toNat ≤ q.toNat ∧ q.toNat < c.fr.base.toNat + 8) → s1.data.dmem.get? q = s.data.dmem.get? q := fun q hq ↦ A1.same q fun hx ↦ hq (by
        rw [B8, Sym.inRange_iff (by omega)] at hx
        exact hx)
      have off : ∀ o, 16 ≤ o → o < frameSize + 8 → s1.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o) = s.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o) := fun o h1 h2 ↦
        so _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      refine ⟨h.rsp, h.df, fun q hq ↦ A1.kept q (h.kept q hq), fun q h1 h2 ↦ (so q fun hx ↦ h1 ((onStk_iff he).2 (by omega))).trans (h.same q h1 h2),
        (so _ fun hx ↦ it_offstk R1 ((onStk_iff he).2 (by omega))).trans h.it, fun o h1 h2 ↦ (off o (by omega) h2).trans (h.frame o h1 h2),
        wordAt_move h.slot fun i hi ↦ by rw [addr_add]; exact off _ (by omega) (by omega), h.regs⟩
    obtain ⟨hmem, hrd, hnames⟩ := mem hd1
    have hslots := slots hd1
    have hr : rspOf s1.data = c.fr.base + BitVec.ofNat 64 0 := A1.rsp.trans (B8.trans (BitVec.add_zero _).symm)
    obtain ⟨-, -, -, a4⟩ := callee_stk (Sc := Sc) he hr (by decide) hSc
    have h0 : LonePre rt Sc r1 (JobRd s1.data.dmem (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N)) ((eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks)
        [] r1.live s1.data := lone_pre he R1 hd1 rfl hr (by decide) hSc
      (fun q hq ↦ hq.elim (fun hq ↦ ⟨(hrd q hq).1, (hrd q hq).2.1⟩) fun hq ↦ ⟨(hslots q hq).2.1, (hslots q hq).2.2.1⟩) fun q hq ↦ (hslots q hq).2.2.2.2
    have hpre := one_pre hmem h0.rt.1 (by have := he.align; rw [hr, BitVec.add_zero, b1]; omega) A1.df
      (by rw [A1.rdi]; exact (kit_off c 600).symm) A1.rsi A1.rdx (fun q hq ↦ (R1.stk q (a4 q hq).1).2.2.2) h0 fun q hq hx ↦ by
        obtain ⟨x1, x2⟩ := a4 q hx
        rcases hq with hq | hq
        · have := (hrd q hq).2.2 x1
          omega
        · exact (hslots q hq).2.2.2.1 x1
    have hgo := hcl _ _ _ _ _ hpre
    have e1 : s1 = ⟨s1.data, Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel⟩ := by rw [← A1.pc]
    rw [e1]
    refine (AllocGo.lone hL h0 _ [] r1 ⟨s1.data, Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel⟩ h0.start hgo).bind fun s2 h2 ↦ ?_
    rcases h2 with h2 | ⟨σ2, bs, hlone, hpc2, hrsp2, hsv, hdf2, ph, hperm, -, -, hparts⟩
    · exact .done _ (.inl h2)
    refine (lone_381 (x := 0) (m0 := s1.data) hp' he hS E hd1 rfl hr (by decide) hSc hlone (fun q hq ↦ ⟨(hslots q hq).1, (hslots q hq).2.1, (hslots q hq).2.2.1, (hslots q hq).2.2.2.1⟩) hnames
      hperm (fun t ht ↦ hparts t (Nat.zero_le t) ht) hslot (hpc2.trans A1.ret) (by rw [hrsp2, A1.rsp, B8]) hdf2 fun x hx ↦ ?_).mono fun _ ↦ .inr
    have hs : calleeSaved x = true ∧ x ∈ initKr := (show ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), calleeSaved x = true ∧ x ∈ initKr by simp [initKr, calleeSaved]) x hx
    exact (hsv x hs.1).trans ((A1.regs x hx).trans (h.regs x hs.2))
  · -- no task
    have hd1 : HeadS c tb d1 { s.data with dmem := s1.data.dmem } := by rw [hmem1]; exact h
    obtain ⟨-, hrd, hnames⟩ := mem hd1
    have hslots := slots hd1
    have hr : rspOf s1.data = c.fr.base + BitVec.ofNat 64 8 := hrsp1.trans (kit_rsp c)
    have h0 : LonePre rt Sc r1 (JobRd s1.data.dmem (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N)) ((eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks)
        [] r1.live s1.data := lone_pre he R1 hd1 rfl hr (Nat.le_refl _) hSc
      (fun q hq ↦ hq.elim (fun hq ↦ ⟨(hrd q hq).1, (hrd q hq).2.1⟩) fun hq ↦ ⟨(hslots q hq).2.1, (hslots q hq).2.2.1⟩) fun q hq ↦ (hslots q hq).2.2.2.2
    have ht : (eoPlan c g hs.length).tasks = 0 := hn
    refine (lone_381 (ph := fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) (m0 := s1.data) hp' he hS E hd1 rfl hr (Nat.le_refl _) hSc h0.start
      (fun q hq ↦ ⟨(hslots q hq).1, (hslots q hq).2.1, (hslots q hq).2.2.1, (hslots q hq).2.2.2.1⟩) hnames
      (by rw [ht]; exact .refl _) (fun t h' ↦ absurd h' (by omega)) hslot hpc1 (hrsp1.trans (kit_rsp c)) hdf1 fun x hx ↦ ?_).mono fun _ ↦ .inr
    have hs : x ∈ initKr := (show ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), x ∈ initKr by simp [initKr]) x hx
    exact (hrg1 x hx).trans (h.regs x hs)

/-- **The inline path** (371 to 381): the closure on the caller's thread, or no task. -/
theorem plan_inline (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data) (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N))
    (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c) (hSc : Sc ≤ c.S) (hL : LoneLib rt tb)
    {stop : MachineState → Prop} (hcl : ClosFn rt Sc tb stop) (hpc : s.pc = Host.addrOf (k + 371)) (h : HeadS c tb d1 s.data) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') s :=
  (plan_inline_pool hp' he he2 hS hA R0 E hHq hrt hk hH hM hG hro hSc hL hcl hpc h).mono fun _ h ↦ h.imp_right And.left

/-- **`plan_ready`, where `POOL` stays as it is.** -/
theorem plan_ready_pool (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) {Cs : MachineState → Prop} (hS : 8 ≤ c.S)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem)
    (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T) (hHq : ∀ q, H q → Hq q)
    (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data) (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N))
    (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c) (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S)
    (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs) (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs)
    (hs1 : (s.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 s.data) ∨
      ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t s) :
    Eventually (step1 Host.exe) (fun st' ↦ Cs st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st' ∧ ∀ q, InPool q → st'.data.dmem.get? q = d1.dmem.get? q) s := by
  rcases hs1 with ⟨hpc, h⟩ | ⟨p, wp, sc, M, t, A⟩
  · exact plan_inline_pool hp' he he2 hS hA R0 E hHq hrt hk hH hM hG hro (by omega) hL (hcl tb) hpc h
  have ag := eo_agree he R0 E A.st hHq hrt hk
  have hSl : ∀ q, (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q → ¬ H1 q ∧ ¬ OnStk c q := fun q hq ↦ by
    have hin := slot_in hq
    obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt (mem_chBlk (pos_of_in hin)) hin
    exact ⟨(quiet_byte R0 E A.st a1 a2 a3 a4).2.2.2, a4⟩
  refine (plan_lock hp' he he2 hA R0 E hHq hrt hk hH hG hro hvt hSd hbud hst hd hcl A).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨σ1, l1, X⟩
  · exact .done _ (.inl h2)
  refine (clear_run hp' he hS E.real (site_378 he hA E A hSd (fun q hq ↦ (hSl q hq).2) X)).mono fun s3 ⟨a1, a2, a3, a4, a5, a6⟩ ↦ .inr ?_
  suffices h : ∃ r1' H1' d1' T Fd Nm r2 H2 bs ph, Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1' H1' d1' T ∧ (∀ q, Nm q → R q) ∧
      JobDone rt c (readyVocab tb cell off σs ms) Fd ((eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks) Nm (eoPlan c g hs.length).tasks (eoPlan c g hs.length).slot
        (fun t ↦ numberTask (taskHints (eoLists nc hs) t)) r1' H1' d1' r2 H2 bs ph s3.data ∧ d1' = d1 by
    obtain ⟨r1', H1', d1', T', Fd, Nm, r2, H2, bs, ph, h1, h2, h3, h4⟩ := h
    refine ⟨⟨a1, a2, a3, fun x hx ↦ (a4 x hx).trans ?_, r1', H1', d1', T', Fd, Nm, r2, H2, bs, ph, h1, h2, h3⟩, h4 ▸ h3.pool⟩
    show d1.regs.get64 x = st.data.regs.get64 x
    rw [E.regs]
  · obtain ⟨m1, m2⟩ := env_mem he he2 hA hrt hH hG hro ag
    have hJ : ∀ q, planJ s.data.dmem (eoPlan c g hs.length) (eoLists nc hs) (hintPtr c ctrl N) q → ¬ H1 q := by
      intro q hq
      rcases hq with hq | hq
      · rcases m2 q hq with ⟨o, h1, h2, rfl⟩ | hq | ⟨a, n, ha, -, hq⟩
        · exact (E.real.stk _ (he.ok.frame_scratch (ProverAsm.Runtime.inRange_add (show o < frameSize + 8 by have : frameSize = 2896 := rfl; omega)))).2.2.1
        · obtain ⟨a1, a2, a3, a4, -⟩ := block_free he hHq hrt (mem_evBlk (pos_of_in hq)) hq
          exact (quiet_byte R0 E A.st a1 a2 a3 a4).2.2.2
        · obtain ⟨a1, a2, a3, a4⟩ := area_free he hHq hrt hk ha hq
          exact (quiet_byte R0 E A.st a1 a2 a3 a4).2.2.2
      · exact (hSl q hq).1
    obtain ⟨H2, bs, ph, D⟩ := site_done he E.real A hSd X hJ (plan_slot_in m1.slotsNW) a6 a5
    exact ⟨r1, H1, d1, T, _, _, σ1, H2, bs, ph, E, fun q hq ↦ names_in he hA hH hM ag hq, D, rfl⟩

/-- **The dispatch with the runtime set up**, from the two places where `plan_enter` ends (371 or the lock) to 381, or a stop of a claim, which is in `Cs` (`StopsOk`). -/
theorem plan_ready (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) {Cs : MachineState → Prop} (hS : 8 ≤ c.S)
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem)
    (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T) (hHq : ∀ q, H q → Hq q)
    (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data) (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N))
    (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c) (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S)
    (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs) (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs)
    (hs1 : (s.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 s.data) ∨
      ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t s) :
    Eventually (step1 Host.exe) (fun st' ↦ Cs st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') s :=
  (plan_ready_pool hp' he he2 hS hA R0 E hHq hrt hk hH hM hG hro hvt hSd hbud hst hd hL hcl hs1).mono fun _ h ↦ h.imp_right And.left

/-- **`Plan::new`'s dispatch** (244 to 381) at the real runtime, or a stop in `Stp`: a stop of the two setups (`hset`), or of a
claim, which is in `Cs` (`StopsOk`). -/
theorem plan_381 (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Stp Cs : MachineState → Prop} (hset : SetupStops Stp rt tb off) (hcs : ∀ st, Cs st → Stp st)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs) (hd : DrainSpecMachine rt Sd cell off)
    (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFn rt Sd tb' Cs) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') st := by
  have hS : 8 ≤ c.S := by omega
  refine (plan_enter hset hp' he he2 hvn hdk hSt hSp htopo hpool hA R0).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨r1, H1, d1, T, E, h1⟩
  · exact .done _ (.inl h1)
  · exact (plan_ready hp' he he2 hS hA R0 E hHq hrt hk hH hM hG hro hvt hSd hbud hst hd hL hcl h1).mono fun _ h ↦ h.imp_left (hcs _)
end

#guard_axioms plan_ready_pool
#guard_axioms plan_ready
#guard_axioms plan_381

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
