module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.EnterRun
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Env
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.SiteJob
public import ProverAsm.Contract.Prove.PoolEntry
public import ProverAsm.Runtime.SharedAlloc
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch at its lock (262)

The site's proof (`plan_site`) reads the state at the lock as the entry of a call with the same stack. Here are its premises, from the real runtime at the head (`Entered`)
and from the head's walk (`HeadS`).

- `obj_held`: the setups' objects are of the shared memory; `HeldHeap`: the shared memory is heap at the call's entry;
- `HeadS.rtPre`, `HeadS.img`: the runtime and the image at the lock;
- `lock_ready`, `lock_entry`, `lock_pt`: the pool there, `EntryOk`, and the site's `Pt`;
- `lock_byte`, `lock_plan`: the job's bytes and the job.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (initKr eoVt)

@[expose] public section

/-- The function's machine at its entry, with the memory `d`. -/
abbrev entAt (c : Call) (d : DataMem) : MachineData := { c.m0 with dmem := d }

/-- The site's RSP. -/
abbrev siteF (c : Call) : BitVec 64 := c.fr.base + 8#64

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {σs : RtState} {ms : MachineData} {r r1 : RtState}
  {H H1 M Hq : BitVec 64 → Prop} {d d1 s : MachineData} {t : Option GPowHdr} {p wp : BitVec 64} {sc : Scratches} {q : BitVec 64} {Sh : Shared} {V : ExecVocab} {L : List Region}

/-! ## The shared memory -/

omit [Kraken.Labels] in
private theorem obj_split : ∀ o ∈ setupObjs, o ∈ topoObjs ∨ o ∈ spawnObjs ∨ (∃ l ∈ readyStatics, o = .static l) ∨ o ∈ threadObjs := by decide +kernel

/-- **The setups' objects are of the shared memory.** -/
theorem obj_held (hv : VocabSt tb cell off σs ms r d.dmem M t) (hoff : ScratchDtpoff off) {o : Obj} (ho : o ∈ setupObjs) (hq : InRange (o.at tb).1 (o.at tb).2 q) :
    M q ∨ StatByte tb q := by
  rcases obj_split o ho with ho | ho | ⟨l, hl, rfl⟩ | ho
  · exact .inr (.inr (.inr (.inl (by rw [topoStatics_eq]; exact ⟨_, List.mem_map.mpr ⟨o, ho, rfl⟩, hq⟩))))
  · exact .inr (.inr (.inr (.inr (by rw [spawnStatics_eq]; exact ⟨_, List.mem_map.mpr ⟨o, ho, rfl⟩, hq⟩))))
  · exact .inr (.inl ⟨l, hl, hq⟩)
  · refine .inl (hv.ready.thread q ?_)
    simp only [threadObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact .inl (by rw [scratchCell_obj hoff]; exact hq)
    · exact .inr (.inl (by rw [hv.cellEq]; exact hq))
    · exact .inr (.inr (.inl hq))

/-- What a call of the walk sees as the runtime's memory: the real runtime's, and the shared memory. -/
theorem view_heap {f : ProverX64V3Clmul.Execute.SegRun.Fr} (hHq : ∀ q, H q → Hq q) (hrt : f.RtNow (plainView r Hq) L d) (hk : f.Keeps d) (hq : r.own q ∨ H q ∨ (d.dmem.get? q).isNone) : f.Heapish q := by
  rcases hq with hq | hq | hq
  · exact hrt.own q (.inl hq)
  · exact hrt.own q (.inr (.inl (.inl (hHq q hq))))
  · exact hk.heapish hq

/-- **The shared memory at the head is heap at the entry.** -/
theorem Entered.heap (E : Entered rt c tb off V r H d r1 H1 d1 T) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) L d) (hk : c.fr.Keeps d) (hq : H1 q ∨ r1.own q) : c.fr.Heapish q := by
  have src : Source r d (fun _ ↦ False) q → c.fr.Heapish q := fun hx ↦ by
    rcases hx with hx | hx | ⟨_, hf, -⟩
    · exact view_heap hHq hrt hk (.inl hx)
    · exact view_heap hHq hrt hk (.inr (.inr hx))
    · exact hf.elim
  rcases hq with hq | hq
  · exact (E.grow q hq).elim (fun hq ↦ view_heap hHq hrt hk (.inr (.inl hq))) src
  · exact src (E.mv.own q hq)

/-! ## The runtime and the image at the lock -/

theorem it_obj_ne (hl : ImageLink proveImage tb) (hI : setupImage.Sub proveImage) {o : Obj} (ho : o ∈ setupObjs) (hne : o ≠ .cell (inTaskDtpoffLabel, 1))
    (hq : InRange (o.at tb).1 (o.at tb).2 q) : q ≠ tb + addrOf inTaskDtpoffLabel := fun e ↦
  obj_disjoint hl (setupObj_in hI ho) (setupObj_in hI inTask_obj) hne hq (e ▸ ProverAsm.Runtime.inRange_self Nat.one_pos)

/-- A byte of the image but `IN_TASK`, or of the shared memory but `IN_TASK`, is the head's. -/
theorem HeadS.same_img (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) {g : BitVec 64 × Nat} (hg : g ∈ imageRegions proveImage tb)
    (hq : InRange g.1 g.2 q) (hne : q ≠ tb + addrOf inTaskDtpoffLabel) : s.dmem.get? q = d1.dmem.get? q := h.same q (fun hs ↦ R.img.stk q hs ⟨g, hg, hq⟩) hne

theorem HeadS.fixed (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) {g : BitVec 64 × Nat} (hg : g ∈ proveImage.fixed) (hq : InRange g.1 g.2 q) :
    s.dmem.get? q = d1.dmem.get? q :=
  h.same_img R (fixed_region hg) hq fun e ↦ obj_fixed R.img.link (setupObj_in R.img.sub inTask_obj) hg hq (e ▸ ProverAsm.Runtime.inRange_self Nat.one_pos)

theorem it_img (R : RealAt rt c tb off Sh r1 H1 d1.dmem) : (d1.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome ∧ ¬ r1.own (tb + addrOf inTaskDtpoffLabel) ∧
    GotApart (tb + addrOf inTaskDtpoffLabel) 1 := by
  obtain ⟨h1, h2, h3, -, -⟩ := R.img.byte (Obj.region (setupObj_in R.img.sub inTask_obj)) (q := tb + addrOf inTaskDtpoffLabel) (ProverAsm.Runtime.inRange_self Nat.one_pos)
  exact ⟨h1, h2, h3⟩

theorem HeadS.rtAt (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) : RtAt rt r1 s.dmem := by
  obtain ⟨-, i2, i3⟩ := it_img R
  refine ProverX64V3Clmul.Runtime.RtAt.of_same (W := fun q ↦ OnStk c q ∨ q = tb + addrOf inTaskDtpoffLabel) R.rt h.kept
    (fun q hq ↦ h.same q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx)) (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
  · exact hq.elim (fun hq ↦ (R.stk q hq).2.1) fun hq ↦ hq ▸ i2
  · rcases hq with hq | hq
    · exact (R.stk _ hq).2.2.2 l hl i hi (ProverAsm.Runtime.inRange_self Nat.one_pos)
    · exact i3 l hl i hi (hq ▸ ProverAsm.Runtime.inRange_self Nat.one_pos)

/-- **The runtime at the lock**, with the call's stack. -/
theorem HeadS.rtPre (he : Entry c) (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) : RtPre rt (c.S + frameSize) r1 (entAt c s.dmem) := by
  have ha := h.rtAt R
  exact ⟨⟨he.ok.1.1, he.ok.1.2.1, fun i hi ↦ h.kept _ (R.stk _ (inRange_of_lt _ (n := c.S + frameSize + 8) hi)).1⟩, ha.1, ha.2.1, fun q hq ↦ (R.stk q hq).2.1,
    ha.2.2, fun l hl i hi hq ↦ (R.stk _ hq).2.2.2 l hl i hi (ProverAsm.Runtime.inRange_self Nat.one_pos)⟩

/-- **The image at the lock.** -/
theorem HeadS.img (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) : ImageHere proveImage (c.S + frameSize) r1 tb off (entAt c s.dmem) := by
  have fix : ∀ g ∈ proveImage.fixed, ∀ q, InRange g.1 g.2 q → s.dmem.get? q = d1.dmem.get? q := fun g hg q hq ↦ h.fixed R hg hq
  refine ⟨R.img.sub, R.img.link, R.img.file.of_same fix, R.img.loader.of_same (m' := entAt c s.dmem) fix,
    fun g hg ↦ ⟨fun i hi ↦ h.kept _ ((R.img.image g hg).1 i hi), (R.img.image g hg).2⟩, ?_, R.img.stk⟩
  refine R.img.hole.of_sameOutside (R := fun q ↦ OnStk c q ∨ q = tb + addrOf inTaskDtpoffLabel) (fun q hq ↦ h.same q (fun hx ↦ hq (.inl hx)) fun hx ↦ hq (.inr hx)) fun q hq ↦ ?_
  exact hq.elim (fun hq ↦ (R.stk q hq).1) fun hq ↦ hq ▸ (it_img R).1

/-! ## The pool at the lock -/

/-- **The pool's names, unpacked**: its bytes are of the shared memory. -/
theorem names_held (hm : ∀ q, H1 q ↔ vocabMem tb M t q) (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hq : PoolHeld r1 T p wp sc d1.dmem q) : H1 q :=
  (hm q).2 (.inl (.inl (hn.2.2.2.2 q hq).1))

/-- **The pool at the lock is the head's.** -/
theorem lock_ready (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t) (hm : ∀ q, H1 q ↔ vocabMem tb M t q)
    (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hT : 2 ≤ T) :
    PoolReady r1 T p wp cell sc s.dmem ∧ (∀ q, PoolMem p wp T s.dmem q ↔ PoolMem p wp T d1.dmem q) ∧ PoolPlaces r1 T p wp cell sc s.dmem := by
  have held := fun q ↦ names_held (q := q) hm hn
  obtain ⟨htb, hoff, hp, hpl, -⟩ := hn
  have hpl := hpl hT
  have PP := hp.1.2.1 hT
  have offs : ∀ q, H1 q → ¬ OnStk c q := fun q hq hs ↦ (R.stk q hs).2.2.1 hq
  have pm : ∀ q, PoolMem p wp T d1.dmem q → s.dmem.get? q = d1.dmem.get? q := fun q hq ↦
    h.same q (offs q (held q (.inl hq))) fun e ↦ PP.itApart (by rw [htb]; exact e ▸ hq)
  have hPM : ∀ q, PoolMem p wp T s.dmem q ↔ PoolMem p wp T d1.dmem q := ProverX64V3Clmul.Runtime.poolMem_congr fun q hq ↦ pm q ⟨hT, .inr (.inl hq)⟩
  have ob : ∀ {o : Obj}, o ∈ setupObjs → o ≠ .cell (inTaskDtpoffLabel, 1) → ∀ q, InRange (o.at tb).1 (o.at tb).2 q → s.dmem.get? q = d1.dmem.get? q := fun ho hne q hq ↦
    h.same_img R (Obj.region (setupObj_in R.img.sub ho)) hq (it_obj_ne R.img.link R.img.sub ho hne hq)
  -- A worker's `WORKER_ID` is a thread's word, of the shared memory, and not `IN_TASK`, which the threads do not write.
  have hid : ∀ q, IdMem T sc.tbs q → s.dmem.get? q = d1.dmem.get? q := fun q ⟨i, h0, hi, hq⟩ ↦
    h.same q (offs q (held q (.inr (.inr (.inl ⟨i, hi, .inl hq⟩))))) fun e ↦
      (hp.2.2.2.1 hT).1 (by rw [htb, ← e]; exact .inr ⟨i, h0, hi, hq⟩)
  refine ⟨ProverAsm.Runtime.PoolReady.of_agree hp ⟨rfl, rfl⟩ (h.rtAt R).2.1 (fun q _ hq ↦ h.kept q hq) (fun q hq _ ↦ ?_) (fun _ ↦ id) (fun _ ↦ id)
    (fun _ ↦ .inl) hid, hPM,
    hpl.of_mem ⟨rfl, rfl⟩ fun q ↦ (hPM q).1⟩
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩
  · exact pm q hq
  · exact ob topology_obj nofun q (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
  · exact ob pool_obj nofun q (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide))
  · exact ob worker_obj (by decide +kernel) q (show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from hv.cellEq ▸ hq)
  · exact ob panic_obj nofun q hq
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [htb, hoff, scratchCell_obj R.img.loader.scratch] at hq
      exact ob scratch_obj (by decide +kernel) q hq
    · refine h.same q (offs q (held q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩)))) fun e ↦ ?_
      exact hpl.cells i h0 hi q hq (.inr (.inr (.inl (by rw [htb]; exact e))))

/-- **All bytes of the pool and of its threads are of the shared memory.** -/
theorem pool_held (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t) (hm : ∀ q, H1 q ↔ vocabMem tb M t q)
    (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hT : 2 ≤ T) {d' : DataMem} (hp : PoolReady r1 T p wp cell sc d')
    (hPM : ∀ q, PoolMem p wp T d' q → PoolMem p wp T d1.dmem q) (hq : PoolBytes r1 T p wp cell sc.tbs d' q) : H1 q := by
  have held := fun q ↦ names_held (q := q) hm hn
  have ob : ∀ {o : Obj}, o ∈ setupObjs → ∀ q, InRange (o.at tb).1 (o.at tb).2 q → H1 q := fun ho q hq ↦ (hm q).2 (.inl (obj_held hv R.img.loader.scratch ho hq))
  have thr : ∀ i, 0 < i → i < T → InRange (r1.thr i) threadBytes q → H1 q := fun i h0 hi hq ↦ held q (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hq⟩⟩)))
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨-, h0, ho, hq⟩ | hq⟩ | ⟨-, ⟨i, h0, hi, hq | hq⟩ | hq⟩
  · exact held q (.inl (hPM q hq))
  · exact ob topology_obj q (Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide))
  · exact ob pool_obj q (Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide))
  · exact ob worker_obj q (show InRange (tb + addrOf workerIdDtpoffLabel) 8 q from hv.cellEq ▸ hq)
  · exact ob panic_obj q hq
  · rw [((hp.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 ho] at hq
    exact thr i h0 hi hq
  · exact held q (.inr (.inr (.inl ⟨i, hi, .inl hq⟩)))
  · exact thr i h0 hi hq
  · exact held q (.inr (.inr (.inl ⟨i, hi, .inr ⟨h0, hq⟩⟩)))
  · exact (hm q).2 (.inl (.inr (.inr (.inl hq))))

/-- A scratch's byte is of the shared memory. -/
theorem scr_held (hm : ∀ q, H1 q ↔ vocabMem tb M t q) (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hq : InRegions (sc.regions T) q) : H1 q :=
  names_held hm hn (.inr (.inl hq))

/-- **The site's entry conditions.** `hvt`: the vtable's slot is off the shared memory. -/
theorem lock_entry (he : Entry c) (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t)
    (hm : ∀ q, H1 q ↔ vocabMem tb M t q) (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hT : 2 ≤ T)
    (hvt : ∀ q, InRange (addrOf eoVt + BitVec.ofNat 64 vtableCall) 8 q → ¬ H1 q) :
    EntryOk rt (c.S + frameSize) r1 T p wp cell sc [] (addrOf eoVt) (entAt c s.dmem) := by
  obtain ⟨l1, l2, l3⟩ := lock_ready h R hv hm hn hT
  have offs : ∀ q, H1 q → ¬ OnStk c q := fun q hq hs ↦ (R.stk q hs).2.2.1 hq
  have K := h.img R
  refine entryOk_of_image (I := proveImage) (by rw [hn.1, hn.2.1]; exact K) (h.rtPre he R) l1 hT l3 (fun q hq ↦ ?_)
    (fun q hq ↦ offs q (scr_held hm hn hq)) fun q hq ↦ ?_
  · obtain ⟨a1, a2, a3⟩ := poolHeld_off l1 (h.rtAt R) (q := q) (hq.elim .inl fun hq ↦ .inr (.inr (.inr ⟨hT, hq⟩)))
    exact ⟨a1, a2, a3, offs q (names_held hm hn (hq.elim (fun hq ↦ .inl ((l2 q).1 hq)) fun hq ↦ .inr (.inr (.inr ⟨hT, hq⟩))))⟩
  · have hs : (eoVt, vtableCall, closLabel) ∈ proveImage.slots := by decide +kernel
    obtain ⟨a1, a2, -, a4, -⟩ := K.byte (fixed_region (slot_fixed hs)) hq
    exact ⟨a1, a2, a4, fun hx ↦ hvt q hq (scr_held hm hn hx)⟩

/-- The site's numbers. -/
theorem siteF_nums (he : Entry c) : (siteF c).toNat = (rspOf c.m0).toNat - 2888 ∧ c.S + 2896 ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := base_nums he
  refine ⟨?_, h2, h3⟩
  show (c.fr.base + BitVec.ofNat 64 8).toNat = _
  rw [toNat_add_ofNat _ _ (by omega), h1]
  omega

/-- **The site before the publication.** -/
theorem lock_pt (he : Entry c) (h : HeadS c tb d1 s) (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t)
    (hm : ∀ q, H1 q ↔ vocabMem tb M t q) (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (hT : 2 ≤ T) {Sd : Nat} (hSd : Sd + drainFrame ≤ c.S)
    (hvt : ∀ q, InRange (addrOf eoVt + BitVec.ofNat 64 vtableCall) 8 q → ¬ H1 q) :
    Pt site rt (c.S + frameSize) r1 T p wp cell sc (entAt c s.dmem) (siteF c) Sd sc.lines r1 s := by
  obtain ⟨l1, l2, -⟩ := lock_ready h R hv hm hn hT
  obtain ⟨n1, n2, n3⟩ := siteF_nums he
  have ha := he.align
  have hN : site.N = 2888 := rfl
  have E := lock_entry he h R hv hm hn hT hvt
  exact
    { two := hT
      entry := ⟨_, E⟩
      top := by rw [n1, hN]; omega
      low := by rw [n1]; omega
      align := by rw [n1]; omega
      stk := fun q h1 h2 ↦ (onStk_iff he).2 (by
        rw [n1] at h1 h2
        rw [hN] at h2
        show (rspOf c.m0).toNat - (c.S + 2896) ≤ _ ∧ _
        omega)
      since := .refl
      live := fun _ hb _ _ ↦ hb
      rt := h.rtAt R
      tls := l1.1.2.2.2.1
      idle := .of_pre (l1.1.2.1 hT)
      ro := fun _ _ ↦ rfl
      vt := fun q hq hx ↦ hvt q hq (pool_held R hv hm hn hT l1 (fun q ↦ (l2 q).1) hx)
      gpc := R.img.noWrap.2.2
      kn := fun _ hx ↦ absurd hx List.not_mem_nil }

/-! ## The job -/

/-- **A byte that the job may use.** -/
theorem lock_byte (R : RealAt rt c tb off Sh r1 H1 d1.dmem) (hv : VocabSt tb cell off σs ms r1 d1.dmem M t) (hm : ∀ q, H1 q ↔ vocabMem tb M t q)
    (hn : PoolNames r1 tb cell off M d1.dmem T p wp sc) (h : HeadS c tb d1 s) (hT : 2 ≤ T) {Sd : Nat} (h1 : (s.dmem.get? q).isSome) (h2 : ¬ r1.own q) (h3 : ¬ H1 q)
    (h4 : GotApart q 1) (h5 : ¬ ((siteF c).toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (siteF c).toNat)) (h6 : ¬ FrW site (siteF c) q) :
    JobByte site r1 T p wp cell sc (entAt c s.dmem) (siteF c) Sd sc.lines r1 s q := by
  obtain ⟨l1, l2, -⟩ := lock_ready h R hv hm hn hT
  exact ⟨h1, fun hx ↦ h3 (pool_held R hv hm hn hT l1 (fun q ↦ (l2 q).1) hx), ⟨h2, h4, fun i hi hx ↦ h3 (scr_held hm hn (hx.elim
    (fun hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩)
    fun hx ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩))⟩, h5, h6⟩

end

end

#guard_axioms lock_pt
#guard_axioms lock_byte

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
