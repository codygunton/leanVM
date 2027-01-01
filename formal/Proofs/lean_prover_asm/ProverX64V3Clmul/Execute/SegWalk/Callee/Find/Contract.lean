module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Contract

/-!
# `GPow::find` on a segment's machine (x86-64)

`heap_base::<Segment>` and `walk::<Segment>`'s inlined `g_log_below` call `GPow::find(gpow, x,
bound)` (`Hints.FindSpec`) on the shared table at `184` of the segment. The call reads the table,
may build `TABLE`, and leaves memory but its stack and `TABLE`'s unchanged (`FindSpec`'s last
conjunct): it leaves the segment's machine. `find_seg` states it: from `SegCallPre` with RDI the
table, it returns with `SegCallPost` of the same machine, its result `findBelow` (`OptU32`), or it
stops.

`SegOn.post_of_tableAny` is `SegOn.post_of_table` (`Callee/Dlog`) without a result and for any
`TABLE` after, built or not: a call whose runtime postcondition writes only `TABLE`'s memory.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m m' : MachineData}

/-- **A call that may build `TABLE`, the machine left**: `SegCallPost` with the machine unchanged
and no write of its own, from the call's runtime postcondition (writes in `TABLE`'s memory),
`TABLE` held after and its new blocks handed out. -/
theorem SegOn.post_of_tableAny (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    {tb' : Option GPowHdr} {ret : SegHdrs → MachineData → Prop}
    (hrp : RtPost rt S σ σ' (TableMem tb') m m') (hdf : m'.df = false)
    (htab : DlogTableAt σ' m'.dmem tb') (hts : TableStep tb tb')
    (hswap : LiveSwap σ σ' [] (tableNew tb tb'))
    (hhand : HandedAll S σ σ' m m' (tableNew tb tb')) (hret : ret h m') (hhk : HoleKept m m') :
    SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False) ret m m' := by
  have H := O.held
  have hF := KeccakGkr.Frame.of_post hrp
  -- `TABLE`'s memory after is none of the runtime's.
  have htabOwn : ∀ p, TableMem tb' p → ¬ σ'.own p := by
    rintro p (hT | ⟨g, hg, b, hb, hpb⟩) ho
    · exact htab.2.2.1 p ⟨_, List.mem_singleton_self _, hT⟩ ho
    · rw [hg] at htab
      exact not_own_of_live hrp.2.2.1 (htab.2.2.2.2.2.2.2.1 b hb).1 hpb ho
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p ho ↦ by
    rcases hrp.2.2.2.2.1 p ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr h1
    · exact absurd ho (htabOwn p h1)
  have hlive : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, by simp⟩)
  have H1 : SegHeld σ' m.dmem sa h s pg pgt ga n gh tb := H.of_rt hlive fun p hp ho ↦
    (hown p ho).resolve_right fun hu ↦ not_isNone_of_isSome (O.foot hp).2.2 hu
  -- `TABLE` after is off the machine's regions, its static groups and the vtable's word.
  have hoff : OffTable tb' (segRegions sa ga pgt n pg h gh s.mem.g) := fun r hr ↦
    off_table_built hts htab hhand (H.disj.1 r hr) (H.regions_pos r hr) (H.regions_mapped r hr)
      (fun p hp ↦ H.notOwned p ⟨r, hr, hp⟩)
      (fun _ hq ↦ by rw [List.mem_singleton.1 hq]; exact H.offTable r hr) r List.mem_cons_self
  have hoffE : ∀ c ∈ emptyCtrls h, OffTable tb' [(c, 16)] := fun c hc ↦ by
    obtain ⟨hnw, hm, ho, -, -, hot, -⟩ := H.empty c hc
    exact off_table_built hts htab hhand hnw (Nat.succ_pos 15) hm
      (fun p hp ↦ ho p ⟨_, List.mem_singleton_self _, hp⟩) hot
  have hvt : OffTable tb' [(addrOf vtableLabel + 32#64, 8)] := by
    obtain ⟨⟨hw, hnw⟩, -, -, hvo⟩ : VtableAt m.dmem ∧ ConstArea σ m S (addrOf vtableLabel + 32#64) 8 :=
      ⟨O.vtable.1, O.vtable.2⟩
    exact off_table_built hts htab hhand hnw (Nat.succ_pos 7) hw.1
      (fun p hp ↦ by have := hvo _ (show (p - (addrOf vtableLabel + 32#64)).toNat < 8 from hp)
                     rwa [base_off] at this) H.vtableOff
  have H2 := H1.agreeT (fun p hp ↦ O.foot_same hrp (hp.elim .inl fun h ↦ .inr (.inr h))
    (O.not_table_built hts hhand hp)) htab hoff hoffE hvt
  refine ⟨hdf, hhk, σ', h, tb', ⟨⟨hrp.1.1, fun p hp ↦ hrp.1.2 p fun h ↦ hp (.inl (h.resolve_right id))⟩,
      (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr (.inr h)).2⟩,
    fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h), H2, rfl, hts, fun b ↦ ?_,
    fun b hb ↦ .inl hb, fun b hb ↦ ?_, fun c hc ↦ hc, hret⟩
  · rw [hswap b]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · by_cases hb : b ∈ h.blocks
        · exact .inr (.inl hb)
        · exact .inl ⟨h1, hb⟩
      · exact .inr (.inr h1)
    · rintro (⟨h1, -⟩ | h1 | h1)
      · exact .inl h1
      · exact .inl (H.live b h1).1
      · exact .inr h1
  · obtain ⟨h1, h2, h3⟩ := hhand b hb
    exact ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (Or.imp_right False.elim), (h3 i hi).2⟩⟩

omit [Kraken.Labels] in
/-- The table and its blocks lie in the machine's regions, in order. -/
theorem gpow_sublist (t : GPow) :
    ((ga, gpowBytes) :: gh.blocks t).Sublist (segRegions sa ga pgt n pg h gh t) := by
  unfold segRegions
  simp only [List.cons_append]
  exact (((List.sublist_append_right _ _).cons _).cons_cons _).cons _

/-- **`GPow::find`'s precondition on the segment's machine**, RDI the table, the bound at most
`MAX_INDEX`. -/
theorem SegOn.findPre {T : Nat} (O : SegOn rt (T + findFrame) σ sa h s pg pgt ga n gh tb m)
    (hal : (rspOf m).toNat % 16 = 8) (hrdi : ga = reg m .rdi) :
    GPowPre rt (T + findFrame) σ gh s.mem.g m ∧ DlogTableAt σ m.dmem tb ∧
      TableOffStack m (T + findFrame) ∧ VtableAt m.dmem ∧ VtableOffStack σ m (T + findFrame) ∧
      ConstsOffTable ∧ OffTable tb ((reg m .rdi, gpowBytes) :: gh.blocks s.mem.g) ∧
      TableBlocksOffStack tb m (T + findFrame) := by
  have H := O.held
  have hsub := gpow_sublist (sa := sa) (pgt := pgt) (n := n) (pg := pg) (h := h) (ga := ga) (gh := gh)
    s.mem.g
  have hmem : ∀ r ∈ (ga, gpowBytes) :: gh.blocks s.mem.g, r ∈ segRegions sa ga pgt n pg h gh s.mem.g :=
    fun r hr ↦ hsub.subset hr
  subst hrdi
  refine ⟨⟨O.rt, O.df.df, hal, O.consts, H.gpow, H.inv, ⟨H.gLive, H.mapped _ (by simp), ?_,
      fun p ⟨r, hr, hp⟩ ↦ H.notOwned p ⟨r, hmem r (by rw [List.mem_singleton.1 hr]; exact List.mem_cons_self), hp⟩, H.got _ (hmem _ List.mem_cons_self)⟩,
      fun r hr ↦ H.consts r (hmem r hr)⟩, H.table, O.tableOff.1, O.vtable.1, O.vtable.2, O.constsOff,
    fun r hr ↦ H.offTable r (hmem r hr), O.tableOff.2⟩
  refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ apart_symm (O.stack r (hmem r hr)))
    (H.disj.2.sublist hsub)⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · exact stack_noWrap O.rt.1
  · exact H.disj.1 r (hmem r hr)

end

public section

/-- **`GPow::find` on the segment's machine** (`find(gpow, x, bound)`, RDI the table at `184` of
the segment, RSI `x`, RDX `bound ≤ MAX_INDEX`): it returns with the machine unchanged, its result
`findBelow x bound` in EAX:EDX, memory changed only on its stack and in `TABLE`'s, or it stops. -/
theorem find_seg [Host] {rt : Runtime} {T : Nat} (hF : FindSpec rt T) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! gpowFindLabel)
      (fun m ↦ SegCallPre rt (T + findFrame) σ sa h s pg pgt ga n gh tb m ∧ reg m .rdi = ga ∧
        (reg m .rdx).toNat ≤ ProverAsm.Model.Hints.maxIndex)
      (fun m m' ↦ SegCallPost rt (T + findFrame) σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
        (fun _ m' ↦ OptU32 m' (s.mem.g.findBelow ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat))
        m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨P, hrdi, hb⟩
  have O := P.toSegOn
  obtain ⟨hG, htab, hts, hvt, hvo, hco, hoff, htbo⟩ := O.findPre P.align hrdi.symm
  refine ((hF σ gh s.mem.g tb).orStop m ⟨hG, hb, htab, hts, hvt, hvo, hco, hoff, htbo⟩).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, σ', tb', hpost, htab', hstep, -, hopt, hkeep⟩ | hstop
  · obtain ⟨hdf, hrp, hno, -, hswap, -, hhand, -, -, hhk⟩ := hpost
    have H := O.held
    -- The table's bytes and blocks are kept, so the call writes only `TABLE`'s memory.
    have hblk : ∀ b ∈ gh.blocks s.mem.g, b ∈ σ'.live := fun b hb ↦
      (hswap b).2 (.inr (List.mem_append_left _ hb))
    have hrp' : RtPost rt (T + findFrame) σ σ' (TableMem tb') m st.data := by
      obtain ⟨hsv, hinv, hla, hso, hown, hgs⟩ := hrp
      refine ⟨⟨hsv.1, fun p hp hm ↦ ?_⟩, hinv, hla, fun p hp ↦ ?_, fun p ho ↦ ?_, hgs⟩
      · by_cases hk : InRegions (gh.blocks s.mem.g) p
        · rw [hkeep p (.inr hk)]; exact hm
        · exact hsv.2 p (fun h' ↦ h'.elim (fun h ↦ hp (.inl h)) hk) hm
      · by_cases hk : InRange (reg m .rdi) gpowBytes p ∨ InRegions (gh.blocks s.mem.g) p
        · exact hkeep p hk
        · exact hso p fun h' ↦ hp (by
            rcases h' with h' | h' | (h' | h' | h') | h'
            · exact .inl h'
            · exact .inr (.inl h')
            · exact absurd (.inl h') hk
            · exact absurd (.inr h') hk
            · exact .inr (.inr (.inl h'))
            · exact .inr (.inr (.inr h')))
      · rcases hown p ho with h' | h' | (h' | h' | h')
        · exact .inl h'
        · exact .inr (.inl h')
        · exact absurd ho (hno p ⟨_, List.mem_singleton_self _, h'⟩)
        · obtain ⟨b, hb, hpb⟩ := h'
          exact absurd ho (not_own_of_live hla (hblk b hb) hpb)
        · exact .inr (.inr h')
    have hswap' : LiveSwap σ σ' [] (tableNew tb tb') := fun b ↦ by
      rw [hswap b]
      simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_append]
      constructor
      · rintro (⟨h1, -⟩ | h1 | h1)
        · exact .inl h1
        · exact .inl (H.gLive b h1).1
        · exact .inr h1
      · rintro (h1 | h1)
        · by_cases hb : b ∈ gh.blocks s.mem.g
          · exact .inr (.inl hb)
          · exact .inl ⟨h1, hb⟩
        · exact .inr (.inr h1)
    exact .inl ⟨hpc, hrsp, O.post_of_tableAny hrp' hdf htab' hstep hswap' hhand hopt hhk⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.SegWalk
