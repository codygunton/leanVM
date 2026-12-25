module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Bridge
public import ProverX64V3Clmul.Hints.AllocContract
public import ProverAsm.Heavy

/-!
# `GPow::extend` as a call on the `Mem` (x86-64)

`memExtend_spec`: `GPow::extend`'s contract (`Hints.ExtendSpec`) on the `Mem`'s g-power table gives
`MemExtendSpec`, with `extendFrame` bytes more of stack. `extend` does not touch `bounded_dlog`'s
table (its contract writes no `TABLE` memory), so `TABLE` stays as it was (`table_kept`).
`MemExtendSpec` asks no bound on `upto` (the dispatch's `max(pc + 2, fp)` has none): at or past
`MAX_INDEX`, `extend`'s assertion stops the run (`ExtendStopSpec`). `memExtend_alloc_spec`: with `upto` below
`MAX_INDEX`, only an allocation failure stops it (`MemExtendAllocSpec`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome not_inRange_of_apart')
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

section
variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ σ' : RtState} {ma : BitVec 64}
  {hm : MemHdrs} {x : Mem GPow} {tb : Option GPowHdr} {h' : GPowHdr} {t' : GPow}
  {m m' : MachineData}

/-- **`TABLE` kept by a call that writes only the `Mem`'s g-power table and its blocks**: held as
before, with the runtime at `σ'`, and apart from the new table. -/
theorem table_kept (P : MemCallPre rt n σ ma hm x tb m)
    (hrt : RtPost rt n σ σ' (fun p ↦ InRange (ma + 48#64) gpowBytes p ∨
      InRegions (hm.gh.blocks x.g) p ∨ False) m m')
    (hno : NotOwned σ' [gpowReg ma])
    (hsw : LiveSwap σ σ' (hm.gh.blocks x.g) (h'.blocks t'))
    (hmv : Moved n σ σ' m m' (hm.gh.blocks x.g) (h'.blocks t')) (hpos : ∀ b ∈ h'.blocks t', 0 < b.2) :
    DlogTableAt σ' m'.dmem tb ∧ OffTable tb (gpowReg ma :: h'.blocks t') := by
  have H := P.held
  have ht := H.table
  have hgh : ∀ {b}, b ∈ hm.gh.blocks x.g → b ∈ memRegions ma hm x := fun hb ↦
    List.mem_cons_of_mem _ (mem_blocks_gh hb)
  have hghnw : ∀ b ∈ hm.gh.blocks x.g, NoWrap b.1 b.2 := fun b hb ↦ H.disj.1 b (hgh hb)
  have hsc : ∀ p, scratch m n p → scratchRet m n p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *
    omega
  -- A region of `TABLE`'s memory: apart from the table and its old blocks, its bytes not the
  -- runtime's and mapped.
  have hTR : ∀ {a : BitVec 64} {k : Nat}, OffTable tb [(a, k)] → NoWrap a k → ∀ p, TableMem tb p →
      ¬ InRange a k p := fun hoff hnwa p hp hpa ↦ by
    obtain ⟨hT, hB⟩ := hoff _ List.mem_cons_self
    rcases hp with hp | ⟨g, rfl, b, hb, hpb⟩
    · exact not_inRange_of_apart' hnwa ht.2.1 hT hpa hp
    · exact not_inRange_of_apart' hnwa (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hB g rfl b hb) hpa hpb
  have hoffR : ∀ r ∈ memRegions ma hm x, OffTable tb [r] := fun r hr r' hr' ↦ by
    rw [List.mem_singleton] at hr'
    subst hr'
    exact H.offTable _ hr
  have hnotG : ∀ p, TableMem tb p → ¬ InRange (ma + 48#64) gpowBytes p ∧
      ¬ InRegions (hm.gh.blocks x.g) p := fun p hp ↦
    ⟨fun hg ↦ hTR (hoffR _ List.mem_cons_self) ((show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)) p hp (H.gpow_sub hg),
      fun ⟨b, hb, hpb⟩ ↦ hTR (hoffR b (hgh hb)) (hghnw b hb) p hp hpb⟩
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions (hm.gh.blocks x.g) p :=
    own_of_rt hrt hno fun _ h ↦ h.elim
  -- `TABLE`'s memory: kept, not the runtime's, its blocks still live.
  have hagT : ∀ p, TableMem tb p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    obtain ⟨ho, hs, hmap⟩ := P.foot_ok (.inr hp)
    refine hrt.2.2.2.1 p fun hc ↦ ?_
    rcases hc with hc | hc | (hc | hc | hc) | hc
    · exact ho hc
    · exact hs (hsc p hc)
    · exact (hnotG p hp).1 hc
    · exact (hnotG p hp).2 hc
    · exact hc
    · exact not_isNone_of_isSome hmap hc
  have hnoT : NotOwned σ' [(addrOf tableLabel, tableBytes)] := by
    rintro p ⟨r, hr, hp⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    rcases hown p ho with h | h | h
    · exact ht.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩ h
    · exact not_isNone_of_isSome (isSome_of_mapped' ht.1 hp) h
    · exact (hnotG p (.inl hp)).2 h
  -- A block of the table built is none of the `GPow`'s.
  have hTB : ∀ g, tb = some g → ∀ b ∈ g.blocks babyTable, b ∈ σ.live ∧ b ∉ hm.gh.blocks x.g ∧
      0 < b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
    intro g hg b hb
    subst hg
    obtain ⟨hl, hmap, hnwb⟩ := ht.2.2.2.2.2.2.2.1 b hb
    have hpos := ht.2.2.2.2.2.blocks_pos hb
    exact ⟨hl, fun hgb ↦ not_apart_self hpos ((H.offTable b (hgh hgb)).2 g rfl b hb), hpos, hmap,
      hnwb⟩
  refine ⟨DlogTableAt.of_rt (Hints.DlogTableAt.of_agree ht hrt.1.2 hagT) hnoT
    fun g hg b hb ↦ (hsw b).2 (.inl ⟨(hTB g hg b hb).1, (hTB g hg b hb).2.1⟩), fun r hr ↦ ?_⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · obtain ⟨hT, hB⟩ := H.offTable _ List.mem_cons_self
    exact ⟨H.gpow_apart hT, fun g hg b hb ↦ H.gpow_apart (hB g hg b hb)⟩
  · refine ⟨hmv.apart hr (hpos r hr) ht.2.1 (by decide) (fun b0 hb0 ↦ (H.offTable b0 (hgh hb0)).1)
      hghnw fun p hp ↦ ⟨ht.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩, isSome_of_mapped' ht.1 hp⟩,
      fun g hg b hb ↦ ?_⟩
    obtain ⟨hl, -, hpos', hmap, hnwb⟩ := hTB g hg b hb
    refine hmv.apart hr (hpos r hr) hnwb hpos' (fun b0 hb0 ↦ (H.offTable b0 (hgh hb0)).2 g hg b hb)
      hghnw fun p hp ↦ ⟨fun ho ↦ ?_, isSome_of_mapped' hmap hp⟩
    have := P.rt.2.2.1.1 b hl _ hp
    rw [add_sub_toNat'] at this
    exact this ho

end

variable [Host] {rt : Runtime} {S : Nat}

/-- **`GPow::extend`'s assertion** (`assert!(upto < MAX_INDEX)`): with `upto` (RSI) at or past
`MAX_INDEX`, the run stops. -/
def ExtendStopSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, SpecOrStop (Kraken.label! gpowExtendLabel)
    (fun m ↦ GPowPre rt (S + extendFrame) σ h t m ∧
      ProverAsm.Model.Hints.maxIndex ≤ (reg m .rsi).toNat)
    (fun _ _ ↦ False)

/-- **`GPow::extend` as a call on the `Mem`, `upto < MAX_INDEX`**: as `MemExtendSpec`, but it stops only on an
allocation failure. The caller gives the bound. -/
@[expose] def MemExtendAllocSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb ma, Shim.SpecOrAlloc (Kraken.label! gpowExtendLabel)
    (fun m ↦ MemCallPre rt S σ ma hm x tb m ∧ reg m .rdi = ma + 48#64 ∧
      x.g.strides.size ≤ (reg m .rsi).toNat / ProverAsm.Model.Hints.stride ∧
      (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex)
    (fun m m' ↦ MemCallPost rt S σ ma hm x tb (x.gGrow (reg m .rsi).toNat) (fun _ ↦ False) []
      (fun _ _ ↦ True) m m')

/-- **`extend`'s return on the `Mem`**: the g-power table grown, the rest of the `Mem` as before. -/
theorem memExtend_post {σ : RtState} {hm : MemHdrs} {x : Mem GPow} {tb : Option GPowHdr} {ma : BitVec 64}
    {m m' : MachineData} (P : MemCallPre rt (S + extendFrame) σ ma hm x tb m) (hdi : reg m .rdi = ma + 48#64)
    (hsz : x.g.strides.size ≤ (reg m .rsi).toNat / ProverAsm.Model.Hints.stride)
    (hlt : (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex)
    (hQ : ∃ σ' h', GPowPost rt (S + extendFrame) σ σ' (reg m .rdi) hm.gh h' x.g
      (x.g.extend (reg m .rsi).toNat) (fun _ ↦ False) none none m m') :
    MemCallPost rt (S + extendFrame) σ ma hm x tb (x.gGrow (reg m .rsi).toNat) (fun _ ↦ False) []
      (fun _ _ ↦ True) m m' := by
  obtain ⟨σ', h', hP⟩ := hQ
  rw [hdi] at hP
  obtain ⟨hdf, hrt, hno, hg, hsw, hmv, hh, hc, hd⟩ := hP
  set k := (reg m .rsi).toNat
  have e : x.g.growTo k = x.g.extend k := by simp only [GPow.growTo, hsz, ↓reduceIte]
  have hinv : (x.g.extend k).Inv := e ▸ (P.held.full.inv.growTo hlt).1
  have hsw' : LiveSwap σ σ' (hm.gh.blocks x.g) (h'.blocks (x.g.extend k)) := fun b ↦ by
    rw [hsw b]
    simp only [tableNew, List.append_nil]
  obtain ⟨htab, hoff⟩ := table_kept P hrt hno hsw' hmv fun b hb ↦ hg.blocks_pos hinv hb
  have G : GPowStep rt (S + extendFrame) σ σ' ma hm x tb tb h' (x.g.extend k) (fun _ ↦ False) m
      m' :=
    { df := hdf
      rt := rtPost_mono hrt fun p hp ↦ hp.imp_right (Or.imp_right fun h ↦ absurd h id)
      notOwned := hno
      gpow := hg
      inv := hinv
      swap := by rw [tableNew_self, List.append_nil]; exact hsw'
      moved := hmv
      handed := fun b hb ↦ by rw [tableNew_self] at hb; exact absurd hb List.not_mem_nil
      consts := hc
      disj := hd.1
      table := htab
      step := fun _ ↦ rfl
      offTable := hoff
      own := own_of_rt hrt hno fun _ h ↦ absurd h id }
  have ex : x.gGrow k = { x with g := x.g.extend k } := by
    show ({ x with g := x.g.growTo k } : Mem GPow) = _
    rw [e]
  rw [ex]
  exact MemCallPost.of_gpow P G (fun _ h ↦ h.elim) trivial

/-- **`GPow::extend` as a call on the `Mem`, `upto < MAX_INDEX`**, stops only on an allocation failure. -/
theorem memExtend_alloc_spec (hex : ExtendAllocSpec rt S) : MemExtendAllocSpec rt (S + extendFrame) := by
  intro σ hm x tb ma m ⟨P, hdi, hsz, hlt⟩
  exact (hex σ hm.gh x.g m ⟨P.gpowPre hdi, hlt⟩).mono fun _ hs ↦
    hs.imp_left fun ⟨h1, h2, hQ⟩ ↦ ⟨h1, h2, memExtend_post P hdi hsz hlt hQ⟩

/-- **`GPow::extend` as a call on the `Mem`**: below `MAX_INDEX` its contract, at or past it its
assertion's stop. -/
theorem memExtend_spec (hex : ExtendSpec rt S) (hstop : ExtendStopSpec rt S) :
    MemExtendSpec rt (S + extendFrame) := by
  intro σ hm x tb ma m ⟨P, hdi, hsz⟩
  by_cases hlt : (reg m .rsi).toNat < ProverAsm.Model.Hints.maxIndex
  swap
  · exact (hstop σ hm.gh x.g m ⟨P.gpowPre hdi, Nat.le_of_not_lt hlt⟩).mono fun st hs ↦
      hs.imp_left fun ⟨_, _, h⟩ ↦ h.elim
  exact (hex σ hm.gh x.g m (P.gpowPre hdi)).mono fun _ hs ↦
    hs.imp_left fun ⟨h1, h2, hQ⟩ ↦ ⟨h1, h2, memExtend_post P hdi hsz hlt hQ⟩

#guard_axioms memExtend_spec
#guard_axioms memExtend_alloc_spec

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
