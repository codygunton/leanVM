module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Moved
public import ProverX64V3Clmul.Execute.ExecOnce.TopoRestart
public import ProverAsm.Contract.Prove.HistEnd
public import ProverAsm.Contract.Prove.TablesKept
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# `execute_once` after `Plan::new`'s dispatch, with the history of the shared memory (x86-64)

The walk of `execute_once` carries what happened to the shared memory since the entry (`histVocab`, for the wide names `ExecVocab.whole`, a built `TABLES` as it was). It must also carry the
number of threads. Up to the dispatch at 244 a `TOPOLOGY` that was detected at the entry has the same bytes (`preVocab`). From 381 on the walk goes on from the
entry `m2` that has the dispatch's `TOPOLOGY` (`atTopo`, `TopoRestart`), and `TOPOLOGY` has the bytes of `m2` (`topoVocab`). The history stays that of the true
entry `m`: a detected `TOPOLOGY` is a step that the function may make.

- `SharedStep.whole`: a step for the fine names is one for the wide ones;
- `topo_kept`: a dispatch does not write a `TOPOLOGY` that was detected;
- **`heldLink_topo`**: `preVocab` takes the dispatch's step (`PlanJob.HeldLink`);
- **`hist_restart`**: the state at 381, from the entry `m2`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock)

public section

variable [Kraken.Labels] {V : ExecVocab} {rt : Runtime} {S : Nat} {σ σ' : RtState} {H H' W : BitVec 64 → Prop} {F : List HeapBlock} {m m' : MachineData}

/-- **A step for the names of `V` is one for the wide names.** -/
theorem SharedStep.whole (hs : V.Sh.At σ m.dmem H) (hl : LiveApart σ m.dmem) (hF : ∀ b ∈ F, b ∈ σ.live)
    (h : SharedStep V rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) m m') :
    SharedStep V.whole rt S σ σ' H H' W (fun b ↦ b ∈ F ∨ V.whole.frees σ m.dmem H b) m m' := by
  have fr : ∀ b, b ∈ F ∨ V.frees σ m.dmem H b → 0 < b.2 → b ∈ F ∨ V.whole.frees σ m.dmem H b := fun b hb h0 ↦ hb.imp_right fun hb ↦ V.frees_held hs hb h0
  have ex : ∀ {p}, (∃ b, (b ∈ F ∨ V.frees σ m.dmem H b) ∧ InRange b.1 b.2 p) → ∃ b, (b ∈ F ∨ V.whole.frees σ m.dmem H b) ∧ InRange b.1 b.2 p :=
    fun ⟨b, hb, hin⟩ ↦ ⟨b, fr b hb (Nat.zero_lt_of_lt hin), hin⟩
  have src : ∀ {p}, Source σ m (fun b ↦ b ∈ F ∨ V.frees σ m.dmem H b) p → Source σ m (fun b ↦ b ∈ F ∨ V.whole.frees σ m.dmem H b) p := fun hp ↦
    hp.imp_right (·.imp_right ex)
  have wr : ∀ {p}, (W p ∨ V.writes σ m.dmem H p ∨ ∃ b, (b ∈ F ∨ V.frees σ m.dmem H b) ∧ InRange b.1 b.2 p) →
      W p ∨ V.whole.writes σ m.dmem H p ∨ ∃ b, (b ∈ F ∨ V.whole.frees σ m.dmem H b) ∧ InRange b.1 b.2 p := fun hp ↦
    hp.imp_right (·.imp (V.writes_held hs) ex)
  exact
    { post := ⟨⟨h.post.1.1, fun p hp ↦ h.post.1.2 p fun hx ↦ hp (hx.imp_right ex)⟩, h.post.2.1, h.post.2.2.1,
        h.post.2.2.2.1.mono fun _ hp ↦ hp.imp_right (·.imp_right (·.imp_left wr)), fun p hp ↦ (h.post.2.2.2.2.1 p hp).imp_right (·.imp_right wr),
        h.post.2.2.2.2.2⟩
      own := fun p hp ↦ src (h.own p hp)
      live := fun b hb ↦ (h.live b hb).imp_right fun hx i hi ↦ src (hx i hi)
      keeps := fun b hb hn ↦ h.keeps b hb fun hx ↦ hn (fr b hx (hl.2.2 b hb).2.2.2.2.1)
      df := h.df
      hole := h.hole
      state := h.state
      grow := fun p hp ↦ (h.grow p hp).imp_right src
      next := fun p hp ↦ (h.grow p hp).imp_right src
      nextFrees := fun b hb ↦ by
        rcases h.live b hb.1 with hb' | hx
        swap
        · exact .inr fun i hi ↦ src (hx i hi)
        obtain ⟨q, hq, hin⟩ := hb.2
        refine .inl ?_
        rcases h.grow q (.inl hq) with (hx | ⟨b', h1, h2, h3⟩) | hx | hx | ⟨b', h1, h3⟩
        · exact .inr ⟨hb', q, hx, hin⟩
        · exact .inr ⟨hb', liveApart_eq hl hb' h1 hin h3 ▸ h2⟩
        · obtain ⟨i, hi, rfl⟩ := range_exists hin
          exact absurd hx (hl.1 b hb' i hi)
        · obtain ⟨i, hi, rfl⟩ := range_exists hin
          exact absurd hx (isNone_absurd ((hl.2.2 b hb').1 i hi))
        · have h0 := Nat.zero_lt_of_lt h3
          have h4 : b' ∈ σ.live := h1.elim (hF b') fun h1 ↦ (V.frees_held hs h1 h0).1
          exact liveApart_eq hl hb' h4 hin h3 ▸ fr b' h1 h0 }

#guard_axioms SharedStep.whole

end

end ProverAsm.Contract.Prove.EntryImage

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove (Source)
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.End (HeapBlock ProgramRepr)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Contract.Commit.Merkle (patch get?_patch)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)
open ProverX64V3Clmul.Hints (tableLabel tableBytes)

@[expose] public section

/-- A byte of `TOPOLOGY`. -/
abbrev InTopo [Kraken.Labels] (p : BitVec 64) : Prop := InRange (addrOf topologyLabel) 24 p

/-- The vocabulary of the walk up to 381: the history since the entry `m`, a `TOPOLOGY` detected there as it was, the image's bytes `X` in no live block. -/
abbrev preVocab [Kraken.Labels] (V : ExecVocab) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (F0 : HeapBlock → Prop)
    (h0 : HistPre V.whole σ H m F0) (X : BitVec 64 → Prop) : ExecVocab := (histVocab V.whole (whole_stable V) σ H m F0 h0).sinceTopo X m.dmem

/-- The vocabulary of the walk from 381 on: the history since the entry `m`, `TOPOLOGY` as in `w`, `X` in no live block. -/
abbrev topoVocab [Kraken.Labels] (V : ExecVocab) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (F0 : HeapBlock → Prop)
    (h0 : HistPre V.whole σ H m F0) (X : BitVec 64 → Prop) (w : DataMem) : ExecVocab := (histVocab V.whole (whole_stable V) σ H m F0 h0).withTopo X w

end

public section

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off n : Nat} {σs σ r : RtState} {ms m : MachineData} {H : BitVec 64 → Prop} {p : BitVec 64} {d w : DataMem}

theorem topoCold_of (h : TopoIs w d) (hc : TopoCold d) : TopoCold w :=
  WordAt.of_agree hc fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (h _ (inRange_add (by show 16 + i < 24; omega))).symm

/-- What the setup of `POOL` writes of the statics, as objects. -/
private def spawnObjs : List Obj :=
  [.static (spawnMinLabel, 8), .static (minStackDlsymLabel, 8), .static (envLockLabel, 12), .cell (spawnHooksDtpoffLabel, 16)] ++ startStatics.map .static

omit [Kraken.Labels] in
private theorem spawnObjs_ok : ∀ o ∈ spawnObjs, o ∈ setupObjs ∧ o ≠ .static (topologyLabel, 24) := by decide +kernel

omit [Kraken.Labels] in
private theorem topoSt_mem : (topologyLabel, 24) ∈ proveImage.statics := by decide +kernel

omit [Kraken.Labels] in
private theorem tableSt_mem : (tableLabel, tableBytes) ∈ proveImage.statics := by decide +kernel

private theorem spawn_off (hI : ImageHere proveImage n σ tb off m) {o : Obj} (ho : o ∈ spawnObjs) (hp : InRange (o.at tb).1 (o.at tb).2 p) : ¬ InTopo p :=
  obj_disjoint hI.link (b := .static (topologyLabel, 24)) (setupObj_in hI.sub (spawnObjs_ok o ho).1) topoSt_mem (spawnObjs_ok o ho).2 hp

private theorem start_off (hI : ImageHere proveImage n σ tb off m) (hp : StartStatic p) : ¬ InTopo p := by
  obtain ⟨l, hl, hp⟩ := hp
  exact spawn_off hI (o := .static l) (List.mem_append_right _ (List.mem_map_of_mem hl)) hp

private theorem table_off (hI : ImageHere proveImage n σ tb off m) (hp : InRange (addrOf tableLabel) tableBytes p) : ¬ InTopo p :=
  obj_disjoint hI.link (a := .static (tableLabel, tableBytes)) (b := .static (topologyLabel, 24)) tableSt_mem topoSt_mem
    (fun e ↦ absurd e (by decide +kernel)) hp

/-- **What a call may write before `POOL` is set up** is none of `TOPOLOGY`'s. -/
private theorem cold_off (hI : ImageHere proveImage n σ tb off m) (ha : TopoApart r tb cell off) {line : BitVec 64 × Nat}
    (hl : 0 < line.2 → lineBlock line ∈ r.live)
    (hp : InRange (addrOf poolLabel) 16 p ∨ InStatics (spawnStatics tb) p ∨ StartStatic p ∨ InScratch (scratchCell tb off) line p) : ¬ InTopo p := by
  rcases hp with hp | ⟨r, hr, hp⟩ | hp | hp | hp
  · exact ha.stat (poolLabel, 16) (by decide +kernel) (by decide +kernel) p hp
  · have e : spawnStatics tb = spawnObjs.map (Obj.at tb) := rfl
    rw [e] at hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
    exact spawn_off hI ho hp
  · exact start_off hI hp
  · exact ha.thread p (.inl hp)
  · exact ha.live _ (hl (line_ne hp)) p hp

/-- **A detected `TOPOLOGY` is not written** by a dispatch from `r` in `d`. `hI`: the image at the entry; `hr`: `TOPOLOGY` is in no live block at `r`. -/
theorem topo_kept (hI : ImageHere proveImage n σ tb off m) (hr : ∀ b ∈ r.live, ∀ q, InRange b.1 b.2 q → ¬ InTopo q)
    (h : (readyVocab tb cell off σs ms).Sh.At r d H) (hc : ¬ TopoCold d) (hp : InTopo p) : ¬ (readyVocab tb cell off σs ms).writes r d H p := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  have ha0 := topoApart_of_image hI hv.cellEq
  have ha : TopoApart r tb cell off := ⟨hr, ha0.stat, ha0.thread⟩
  rintro ((⟨hn, -⟩ | ⟨-, hq⟩ | ⟨T, pool, wp, sc, h2, hn, hq⟩) | ⟨-, hq⟩)
  · exact hv.ready.topology.elim hc fun ⟨T, _, hT⟩ ↦ hn ⟨T, hT⟩
  · rcases hq with hq | hq | hq | ⟨line, ⟨h1, -⟩, hq⟩
    · exact cold_off hI ha (line := scratchEmpty) (fun h ↦ absurd h (by decide)) (.inl hq) hp
    · exact cold_off hI ha (line := scratchEmpty) (fun h ↦ absurd h (by decide)) (.inr (.inl hq)) hp
    · exact start_off hI hq hp
    · exact cold_off hI ha (h1 0 Nat.one_pos).2.1 (.inr (.inr (.inr hq))) hp
  · have st : Still tb d p := .inr (.inl ⟨(topologyLabel, 24), by decide +kernel, hp⟩)
    rcases hq with hq | hq | hq
    · exact (hn.2.2.2.2 p (.inl hq)).2 st
    · rcases lateMem_iff.1 hq with hq | hq
      · exact (hn.2.2.2.2 p (.inr (.inr (.inr ⟨h2, hq⟩)))).2 st
      · exact start_off hI hq hp
    · exact (hn.2.2.2.2 p (.inr (.inl hq))).2 st
  · exact table_off hI hq hp

end

/-! ## The history -/

section
variable [Kraken.Labels] {V : ExecVocab} {σ r : RtState} {H Hq X : BitVec 64 → Prop} {m : MachineData} {F0 : HeapBlock → Prop} {d : DataMem} {q : BitVec 64}

/-- **Bytes held at the entry and in no live block** are bytes that the function cannot get. -/
theorem limbo_of (h0 : HistPre V σ H m F0) (hX : ∀ q, X q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hq : X q) : Limbo V σ H m F0 q := by
  obtain ⟨g1, g2⟩ := hX q hq
  obtain ⟨g3, g4, -⟩ := V.Sh.off h0.at' q g1
  exact ⟨.inl g1, fun hs ↦ hs.elim g4 fun hs ↦ hs.elim (isNone_absurd g3) fun ⟨b, hb, hin⟩ ↦
    g2 b (h0.freed hb (Nat.zero_lt_of_lt hin)) hin⟩

/-- **Such bytes are held and in no live block at each later point.** -/
theorem hist_off (h0 : HistPre V σ H m F0) (hX : ∀ q, X q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (h : HistAt V σ H m F0 r d Hq) (hq : X q) :
    Hq q ∧ ∀ b ∈ r.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨H', -, -, -, h4⟩ := h
  have lim := limbo_of h0 hX hq
  have hh := (h4.held q).mpr (.inr lim)
  refine ⟨hh, fun b hb hin ↦ ?_⟩
  rcases h4.live b hb ⟨q, hh, hin⟩ with hx | hx
  · exact (hX q hq).2 b hx hin
  · obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact lim.2 (hx i hi)

variable {tb cell : BitVec 64} {off n T : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem}

/-- **The entry with `TOPOLOGY` detected** is a later point of the history. -/
theorem hist_detect (hI : ImageHere proveImage n σ tb off m) (h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0) (hg : ∀ b ∈ σ.live, GotApart b.1 b.2)
    (hm : ∀ q, (d.get? q).isSome = (m.dmem.get? q).isSome) (hs : SameOutside m.dmem d InTopo) (hw : TopoSince m.dmem d) (hT : T < 2 ^ 64) (ht : TopologyAt T d) :
    HistAt ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0 σ d (HeldMem σ H) := by
  have hat := (readyVocab_topo (X := fun _ ↦ False) (σs := σs) (ms := ms) ⟨h0.at'.1, fun _ _ _ ↦ rfl, fun _ h ↦ h.elim⟩ hI h0.apart hm hs hw hT ht).1
  have htab : TablesKept w0 σ d H := by
    refine ⟨fun hb ↦ ⟨fun p hp ↦ ⟨((h0.at'.2.1 hb).1 p hp).1, (hs p fun hx ↦ ?_).trans ((h0.at'.2.1 hb).1 p hp).2⟩, (h0.at'.2.1 hb).2⟩, .of_state hat (h0.at'.2.2.words.trans fun T' ht' ↦ ?_)⟩
    swap
    · -- a `TOPOLOGY` that is detected at `m` is as it was, so the whole memory is
      have e : ∀ q, d.get? q = m.dmem.get? q := fun q ↦ by
        by_cases hq : InTopo q
        · exact hw (not_topoCold ht') q hq
        · exact hs q hq
      exact ⟨topologyAt_same ht' fun q _ ↦ e q, fun _ _ _ hp ↦ hp.same fun q _ ↦ e q⟩
    rcases hp with hp | ⟨b, hb', hin⟩
    · exact obj_disjoint hI.link (a := .static (ProverAsm.Statement.Build.X64.gPowTablesLabel, 56)) (b := .static (topologyLabel, 24))
        (show _ ∈ proveImage.statics by decide +kernel) topoSt_mem (fun e ↦ absurd e (by decide +kernel)) hp hx
    · exact ((hI.image _ (Obj.region (o := .static (topologyLabel, 24)) topoSt_mem)).2 p hx).2 b ((h0.at'.2.1 hb).2 b hb').1 hin
  have hla : LiveApart σ d := ⟨h0.apart.1, h0.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ by rw [hm]; exact (h0.apart.2.2 b hb).1 i hi, (h0.apart.2.2 b hb).2⟩⟩
  obtain ⟨-, -, -, k3, -⟩ := hist_entry h0 hg
  exact ⟨H, ⟨hat, htab⟩, hla, fun p hp ↦ ⟨by rw [hm]; exact (k3 p hp).1, (k3 p hp).2⟩, {
    held := fun p ↦ ⟨.inl, fun hp ↦ hp.elim id (·.1)⟩
    same := fun p hp hn ↦ absurd hp.1 hn
    grow := fun _ hp ↦ .inl hp
    live := fun _ hb _ ↦ .inl hb
    keeps := fun _ hb _ _ ↦ hb
    writes := fun _ hp ↦ .inl hp
    frees := fun _ hb ↦ .inl (.inr hb) }⟩

/-- **The walk's shared memory takes the dispatch's step.** `hf`, `hm`: the walk's frame is at the entry `m` with the shared memory held; `hX`: the image's bytes `X`
are held at the entry and in no live block there; `hXS`: the statics and the dispatcher's thread-locals are among them. -/
theorem heldLink_topo (hI : ImageHere proveImage n σ tb off m) (h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0)
    (hX : ∀ q, X q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXS : ∀ q, StatByte tb q ∨ OwnThread tb cell off q → X q) {rt : Runtime} {f : SegRun.Fr} {L : List HeapBlock} {e : MachineData}
    (hf : f.σ = view σ (HeldMem σ H) fun _ ↦ False) (hm : f.m0 = m) (hrt : f.RtNow (view r Hq fun _ ↦ False) L e) (hk : f.Keeps e)
    (hat : (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X).Sh.At r e.dmem Hq) :
    PlanJob.HeldLink (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X).Sh (readyVocab tb cell off σs ms) rt X r e Hq := by
  have hXT : ∀ q, InTopo q → X q := fun q hq ↦ hXS q (.inl (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) hq))
  obtain ⟨⟨H1, h1, h2, h3, h4⟩, hts, hXq⟩ := hat
  have heap : ∀ {p}, f.Heapish p → ¬ Hq p → Src0 ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0 p := fun {p} hp hn ↦ by
    unfold SegRun.Fr.Heapish NativeRustcX64.Sym.Cfg.Unm at hp
    rw [hf, hm] at hp
    exact src0_of_heap (d := e) h4 hp h0.apart hn
  refine ⟨hXq, H1, h1.1, fun q hq ↦ h4.held_mono (d := e) hq, fun r' d' H' W hwp hW hs ↦ ?_⟩
  obtain ⟨Hq', g1, g2, g3, -⟩ := hist_step (hV := whole_stable _) (h0 := h0) h1 h2 h3 h4 (SharedStep.whole (V := (readyVocab tb cell off σs ms).tabled w0) h1 h2 (fun _ hb ↦ absurd hb List.not_mem_nil)
    (hs.tabled hI.link hI.sub hI.loader.scratch h1 (fun q hq ↦ (hXq q (hXS q hq)).2)
    (fun _ _ hx ↦ absurd hx (Nat.not_lt_zero _)) (fun q hx hq ↦ hW q hx (h4.held_mono (d := e) (.inl hq))) (fun _ hb ↦ absurd hb List.not_mem_nil) hwp))
    (fun p hp ↦ heap (hrt.own p (.inl hp)) fun hx ↦ (h3 p hx).2.1 hp) (fun p hp ↦ heap (SegRun.Fr.Keeps.heapish hk hp) fun hx ↦ isNone_absurd (h3 p hx).1 hp)
    (fun _ hb ↦ absurd hb List.not_mem_nil) hW fun _ _ hx ↦ absurd hx (Nat.not_lt_zero _)
  refine ⟨Hq', ⟨g1, fun hc q hq ↦ ?_, fun q hq ↦ hist_off h0 hX g1 hq⟩, fun q hq ↦ (g2 q).mpr (.inl hq), fun q hq ↦ ((g2 q).mp hq).imp_right fun hx ↦
    ⟨(g3 q hx).1, fun hn ↦ (g3 q hx).2 (hn.imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, .inr (((readyVocab tb cell off σs ms).tabled w0).frees_held h1 hb.1 hb.2), hin⟩))⟩,
    fun q hq ↦ ((h4.held q).mp hq).imp_right fun hx ↦ (g2 q).mpr (.inr hx)⟩
  -- a detected `TOPOLOGY` has the same bytes after the dispatch
  obtain ⟨k1, k2⟩ := hXq q (hXT q hq)
  refine (hs.post.2.2.2.1 q fun hx ↦ ?_).trans (hts hc q hq)
  rcases hx with hx | hx | (hx | hx | ⟨b, hb, hin⟩) | hx
  · exact (h3 q k1).2.1 hx
  · exact absurd hx (Nat.not_lt_zero _)
  · exact hW q hx k1
  · exact topo_kept hI (fun b hb q hin hq ↦ (hXq q (hXT q hq)).2 b hb hin) h1.1 (fun hd ↦ hc (topoCold_of (hts hc) hd)) hq hx
  · have hb := hb.resolve_left List.not_mem_nil
    exact k2 b (((readyVocab tb cell off σs ms).tabled w0).frees_held h1 hb (Nat.zero_lt_of_lt hin)).1 hin
  · exact isNone_absurd (h3 q k1).1 hx

end

/-! ## The restart -/

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 : DataMem} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData}
  {PR : ProgramRepr} {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
  {k nc T n : Nat} {hs : List (Nat × List RHint)} {M F : DataMem → Prop} {D R X : BitVec 64 → Prop} {bl' E : List Region} {g : Nat → BitVec 64}
  {ph : Nat → PartHdr} {st : MachineState}

/-- **`execute_once`'s precondition for the walk up to 381.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.preVocab {V : ExecVocab} (h : ExecuteOncePre V.whole Z σ0 m0 PR rt S σ H x program bl seg m)
    (hX : ∀ q, X q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ExecuteOncePre (ExecOnce.preVocab V σ H m (· ∈ onceBuf m) h.histPre X) Z σ0 m0 PR rt S σ (HeldMem σ H) x program bl seg m :=
  (h.hist (whole_stable V)).sinceTopo fun q hq ↦ ⟨.inl (hX q hq).1, (hX q hq).2⟩

/-- **The state at 381 from the entry `m2` with the dispatch's `TOPOLOGY`**, the history that of the true entry `m`. `X`: the image's writable bytes, `TOPOLOGY`
among them. -/
theorem hist_restart (h : ExecuteOncePre ((readyVocab tb cell off σs ms).tabled w0).whole Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hI : ImageHere proveImage n σ tb off m) (hX : ∀ q, X q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) (hXT : ∀ q, InTopo q → X q)
    (hP : PlanDone k (onceCall (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X) rt S σ (HeldMem σ H) program m) nc hs M D bl' g st)
    (hx : PlanParts R (onceCall (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X) rt S σ (HeldMem σ H) program m) nc hs M D bl' g E F ph)
    (hT : T < 2 ^ 64) (ht : TopologyAt T st.data.dmem) :
    let m2 := atTopo m st.data.dmem
    let V := topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X m2.dmem
    ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg m2 ∧ TopologyAt T m2.dmem ∧ SameOutside m.dmem m2.dmem InTopo ∧
      SameEntry (onceCall (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X) rt S σ (HeldMem σ H) program m) m2.dmem ∧
      PlanDone k (onceCall V rt S σ (HeldMem σ H) program m2) nc hs M D bl' g st ∧
      PlanParts R (onceCall V rt S σ (HeldMem σ H) program m2) nc hs M D bl' g E F ph := by
  intro m2 V
  classical
  have h1 := h.preVocab hX
  have hget : ∀ q, m2.dmem.get? q = if InTopo q then st.data.dmem.get? q else m.dmem.get? q := fun q ↦ by
    refine (get?_patch _ _ _ q).trans ?_
    split <;> rfl
  have hin : TopoIs st.data.dmem m2.dmem := fun q hq ↦ (hget q).trans (ite_eq_left hq)
  have hout : SameOutside m.dmem m2.dmem InTopo := fun q hq ↦ (hget q).trans (ite_eq_right hq)
  have htop : ∀ q, InTopo q → HeldMem σ H q := fun q hq ↦ .inl (hX q (hXT q hq)).1
  -- the shared memory at 381
  obtain ⟨σ', hr⟩ := hP.at'.p.rt
  obtain ⟨⟨r, H', e, rfl, -, -, ⟨h3, -⟩, h5⟩, -⟩ := id hr.at'
  have heldT : ∀ q, InTopo q → H' q := fun q hq ↦ (h3.2.2 q (hXT q hq)).1
  have hag : ∀ q, InTopo q → st.data.dmem.get? q = e.get? q := fun q hq ↦ h5 q (.inr (.inl (.inl (heldT q hq))))
  have hsince : TopoSince m.dmem m2.dmem := fun hc q hq ↦ ((hin q hq).trans (hag q hq)).trans (h3.2.1 hc q hq)
  have hm : ∀ q, (m2.dmem.get? q).isSome = (m.dmem.get? q).isSome := fun q ↦ by
    by_cases hq : InTopo q
    · have a1 : (m2.dmem.get? q).isSome = true := by
        rw [hin q hq, hag q hq]
        exact ((preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X).Sh.off h3 q (heldT q hq)).1
      rw [a1, (((readyVocab tb cell off σs ms).tabled w0).Sh.off h.shared.1 q (hX q (hXT q hq)).1).1]
    · rw [hout q hq]
  have ht' : TopologyAt T m2.dmem := topoIs_at hin ht
  have hent := hist_detect hI h.histPre h.rt.2.2.2.2.1.2.1 hm hout hsince hT ht'
  have hsh : V.Sh.At σ m2.dmem (HeldMem σ H) := ⟨hent, fun _ _ ↦ rfl, fun q hq ↦ hist_off h.histPre hX hent hq⟩
  have hpre : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ (HeldMem σ H) x program bl seg m2 :=
    h1.change hsh hm fun q hq ↦ hout q fun hx ↦ hq (htop q hx)
  have hcall : onceCall V rt S σ (HeldMem σ H) program m2 =
      (onceCall (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X) rt S σ (HeldMem σ H) program m).restart (plainRt rt V.Sh) m2.dmem := rfl
  have hsame : SameEntry (onceCall (preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X) rt S σ (HeldMem σ H) program m) m2.dmem :=
    ⟨hm, fun q hq ↦ hout q fun hx ↦ hq (.inr (.inl (.inl (htop q hx))))⟩
  rw [hcall]
  refine ⟨hpre, ht', hout, hsame, hsame.planDone (fun q hq ho ↦ ?_) hP fun σ' hr' ↦
    rtAt_known (V := preVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m (· ∈ onceBuf m) h.histPre X) (V' := V) hr' fun r e Hq g1 g2 ↦
      ⟨g1.1, fun p hp ↦ (g2 p hp).trans (hin p hp).symm, g1.2.2⟩, hsame.planParts hx⟩
  -- the return slot
  have hq : InRange (rspOf m) 8 q := hq
  have hsc : scratchRet m (S + frameSize) q := by
    obtain ⟨s1, s2, -⟩ := h.rt.1
    unfold scratchRet InRange at *
    unfold frameSize at *
    bv_omega
  exact ho.elim (h1.rt.2.2.2.1 q hsc) fun hx ↦ (h1.shared.2 q (hx.resolve_right id)).1 hsc

end

end

#guard_axioms topo_kept
#guard_axioms hist_detect
#guard_axioms heldLink_topo
#guard_axioms hist_restart

end ProverX64V3Clmul.Execute.ExecOnce
