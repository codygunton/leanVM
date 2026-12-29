module

public import ProverAsm.Contract.Prove.ColdFinal
public import ProverAsm.Contract.Prove.WarmEnd
public import ProverAsm.Contract.Prove.ColdHole
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-! # The way back from a moved start to the build's own start

A run with a pool that is not set up goes on from a moved start `m1` (`StartKept`): its end is `EndAt` from `m1`. Here
it is turned into the end from the start `m0` that the caller has.

- `StartKept.keeps`, `StartKept.seed`: what the caller keeps at `m0`, and its seed, are the same at `m1`;
- `EndAt.back`, `TraceEnd.back`: the end from `m1` is the end from `m0`;
- `EndAt.unhole`, `TraceEnd.unhole`: the end with a runtime that owns the hole is the end with the runtime `rt`;
- `Cx.Ended.back`: the two steps for the joined run (`Cx.Ended`). -/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Commit.X64.Ood.Entry (LendOff LateIn)
open ProverAsm.Commit.X64.Keep (OffHeap)
open ProverAsm.Contract.Transcript (piBytes)
open ProverAsm.Layout.X64.Build.Back
open NativeRustcX64.Sym.Cfg (Unm)
open ProverX64V3Clmul.Runtime (holeRt withHole not_own_of_withHole rtPre_hole regions_unhole poolReady_unhole)
open ProverAsm.Commit.X64.Finish (length_digestBytes)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

@[expose] public section

variable [Host] {rt rt₀ : Runtime} {S T n off : Nat} {σ0 σ1 σ' : RtState} {tb p wp pool wp0 : BitVec 64}
  {gone hold bs : List (BitVec 64 × Nat)} {a a2 : BuildArgs} {m0 m1 m' : MachineData} {sc sc' : Scratches}
  {line : BitVec 64 × Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {W : ProverAsm.Model.Witness.Columns.StackWitness}
  {Q : BitVec 64 × BitVec 64}

section
variable (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
  (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0))
  (K : StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a2 m0 σ1 T p wp sc m1)
  (hg : ∀ b ∈ gone, b = lineBlock line ∨ b ∈ a.taken) (ha : a2 = a ∨ a2 = a.freeLanes) (hr : m1.regs = m0.regs)

include F K

omit K in
/-- **A byte of a live block off the blocks `gone` is one that a moved start keeps.** -/
theorem WarmStartAt.firm_live {b : BitVec 64 × Nat} {q : BitVec 64} (hb : b ∈ σ0.live) (hq : InRange b.1 b.2 q)
    (hn : ¬ InRegions gone q) : Firm σ0 tb gone m0 q := by
  refine ⟨live_isSome F.runtime.2.2.1 hb hq, fun ho ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_, hn⟩
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact F.runtime.2.2.1.1 b hb i hi ho
  · refine ((F.image r ?_).2 q hx).2 b hb hq
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (prove_sub_all.all hr)
    · exact List.mem_append_right _ (prove_sub_all.cells tb hr)

include hreads in
/-- **A byte of the frame or of the build's reads is kept.** -/
theorem StartKept.read_same {q : BitVec 64} (hq : InRegions (frameRegion S m0 :: buildReads proveBuildLoc m0) q) :
    m1.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨r, hr, hx⟩ := hq
  have hi : ∀ a' : BuildArgs, InRegions (frameRegion S m0 :: callerRegions a' m0) q := fun a' ↦ ⟨r,
    (List.mem_cons.mp hr).elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h)), hx⟩
  have f := F.firm F.gone_line hreads (hi a)
  exact K.same q ⟨f.mapped, f.own, f.image, fun hx ↦ K.goneCaller q hx (hi a2)⟩

include hreads in
/-- A word of the frame is kept. -/
theorem StartKept.frame_same {o k : Nat} (h : o + k ≤ 2888) : ∀ i < k,
    m1.dmem.get? (frameAt m0 o + BitVec.ofNat 64 i) = m0.dmem.get? (frameAt m0 o + BitVec.ofNat 64 i) := fun i hi ↦
  K.read_same F hreads ⟨_, List.mem_cons_self, F.frame_of_rsp (by
    show InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega))⟩

omit F K [Host] in
theorem freeLanes_taken {b : BitVec 64 × Nat} (ha : a2 = a ∨ a2 = a.freeLanes) (hb : b ∈ a2.taken) : b ∈ a.taken := by
  rcases ha with rfl | rfl
  · exact hb
  · simp only [BuildArgs.taken, BuildArgs.freeLanes, ↓reduceIte, List.append_nil, List.mem_append]
      at hb ⊢
    tauto

omit F K in
/-- What the caller keeps is off the start's own blocks. -/
theorem Keeps.off_gone (hg : ∀ b ∈ gone, b = lineBlock line ∨ b ∈ a.taken)
    (hh : Keeps σ0 1 pool wp0 (coldScratch tb off line) a hold m0) {q : BitVec 64} (hq : InRegions hold q) :
    ¬ InRegions gone q := by
  rintro ⟨g, hgm, hx⟩
  rcases hg g hgm with rfl | ht
  · exact hh.scratch q ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr Nat.one_pos,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩ hq
  · exact hh.freed q hq ⟨g, List.mem_append_left _ ht, hx⟩

omit K in
include hg in
theorem Keeps.firm (hh : Keeps σ0 1 pool wp0 (coldScratch tb off line) a hold m0) {q : BitVec 64}
    (hq : InRegions hold q) : Firm σ0 tb gone m0 q :=
  let ⟨b, hb, hx⟩ := hq
  F.firm_live (hh.live b hb) hx (hh.off_gone hg hq)

include hg ha in
/-- **What the caller keeps at `m0` it keeps at `m1`.** -/
theorem StartKept.keeps (hh : Keeps σ0 1 pool wp0 (coldScratch tb off line) a hold m0) :
    Keeps σ1 T p wp sc a2 hold m1 where
  live b hb := K.live b (hh.live b hb) fun hx ↦ by
    have h0 := inRange_self (a := b.1) (F.runtime.2.2.1.2.2 b (hh.live b hb)).2.2.2.2.1
    exact hh.off_gone hg ⟨b, hb, h0⟩ ⟨b, hx, h0⟩
  freed q hq := by
    rintro ⟨g, hgm, hx⟩
    rw [K.trace] at hgm
    exact hh.freed q hq ⟨g, (List.mem_append.mp hgm).elim (fun h ↦ List.mem_append_left _ (freeLanes_taken ha h))
      fun h ↦ List.mem_append_right _ h, hx⟩
  scratch q hs hq := (K.off q (hh.firm F hg hq)).2 hs
  offPool b hb q hq hx := (K.off q (hh.firm F hg ⟨b, hb, hq⟩)).1 (late_shared hx)

omit F in
/-- **A byte of memory that no one owns or writes**, which may be one that the image fixes, is kept, and is no one's at
the moved start. -/
theorem StartKept.idle {q : BitVec 64} (hm : (m0.dmem.get? q).isSome) (ho : OffHeap σ0 q)
    (hx : ¬ InRegions (proveImage.writable ++ proveImage.cells tb) q) :
    m1.dmem.get? q = m0.dmem.get? q ∧ OffHeap σ1 q ∧
      ¬ Shared σ1 T p wp (tb + addrOf workerIdDtpoffLabel) sc m1.dmem q ∧ ¬ InRegions (sc.regions T) q := by
  have hn : ¬ InRegions gone q := fun ⟨g, hgm, hq⟩ ↦
    ho.2 g (K.goneLive g hgm (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)) hq
  have hu : ¬ (σ0.own q ∨ Unm m0 q ∨ InRegions gone q) := by
    rintro (h | h | h)
    · exact ho.1 h
    · exact not_none_of_some hm h
    · exact hn h
  have hoff : OffHeap σ1 q := ⟨fun h ↦ hu (K.own q h), fun b hb hq ↦
    (K.fresh b hb).elim (fun h ↦ ho.2 b h hq) fun h ↦ hu (h q hq)⟩
  by_cases hf : InRegions proveImage.fixed q
  · obtain ⟨r, hr, hq⟩ := hf
    obtain ⟨h1, h2⟩ := K.fixed q ⟨r, prove_sub_all.fixed hr, hq⟩
    exact ⟨h1, hoff, h2⟩
  · have f : Firm σ0 tb gone m0 q := ⟨hm, ho.1, fun ⟨r, hr, hq⟩ ↦ by
      simp only [imageRegions, List.append_assoc] at hr
      exact (List.mem_append.mp hr).elim (fun h ↦ hf ⟨r, h, hq⟩) fun h ↦ hx ⟨r, h, hq⟩, hn⟩
    exact ⟨K.same q f, hoff, K.off q f⟩

omit F K [Host] in
theorem rspOf_regs [Kraken.Labels] (hr : m1.regs = m0.regs) : rspOf m1 = rspOf m0 := by unfold rspOf; rw [hr]

omit F K [Host] in
theorem reg_regs [Kraken.Labels] (hr : m1.regs = m0.regs) (r : Reg64) : reg m1 r = reg m0 r := by unfold reg; rw [hr]

omit F K [Host] in
theorem frameAt_regs [Kraken.Labels] (hr : m1.regs = m0.regs) (o : Nat) : frameAt m1 o = frameAt m0 o := by
  unfold frameAt; rw [rspOf_regs hr]

include hreads hr in
theorem StartKept.word_same {o : Nat} (h : o + 8 ≤ 2888) : frameWord m1 o = frameWord m0 o := by
  show wordOf m1.dmem (frameAt m1 o) 8 = wordOf m0.dmem (frameAt m0 o) 8
  rw [frameAt_regs hr]
  exact ProverAsm.Runtime.wordOf_congr (K.frame_same F hreads h)

include hreads hr in
/-- **The transcript's seed at `m0` is the one at `m1`.** `hx`: its bytes are off the statics and the thread-local cells
that the prover's code writes. -/
theorem StartKept.seed (hs : SeedIn S σ0 1 pool wp0 tb (coldScratch tb off line) iv pi w m0)
    (hx : ∀ q, InRegions (seedRegions w m0) q → ¬ InRegions (proveImage.writable ++ proveImage.cells tb) q) :
    SeedIn S σ1 T p wp tb sc iv pi w m1 := by
  have key := fun q hq ↦ K.idle (hs.isSome hq) (hs.off q hq).1 (hx q hq)
  have e : seedRegions w m1 = seedRegions w m0 := by unfold seedRegions; rw [reg_regs hr]
  have ef : frameRegion S m1 = frameRegion S m0 := by unfold frameRegion; rw [rspOf_regs hr]
  exact {
    slot := (K.word_same F hreads hr (by decide)).trans hs.slot
    iv := by
      rw [reg_regs hr]
      exact fun i hi ↦ (key _ ⟨(reg m0 .r12 + 184#64, 32), List.mem_cons_self,
        inRange_offset (length_digestBytes iv ▸ hi)⟩).1.trans (hs.iv i hi)
    pi := fun i hi ↦ (key _ ⟨(w, 48), List.mem_cons_of_mem _ List.mem_cons_self,
      inRange_offset (ProverAsm.Commit.X64.Ood.Entry.piBytes_len pi ▸ hi)⟩).1.trans (hs.pi i hi)
    noWrap := by rw [e]; exact hs.noWrap
    off := by
      rw [e, ef]
      exact fun q hq ↦ ⟨(key q hq).2.1, (hs.off q hq).2⟩
    scratch := by
      rw [e]
      exact fun q h hq ↦ (key q hq).2.2.2 h
    offPool := by
      rw [e]
      exact fun b hb q hq h ↦ (key q ⟨b, hb, hq⟩).2.2.1 (late_shared h) }

omit F in
/-- The layout's blocks are the same at the two starts. -/
theorem StartKept.layout : layoutBlocks a2.layout m1.dmem (proveBuildLoc.layout m1) =
    layoutBlocks a2.layout m0.dmem (proveBuildLoc.layout m0) := by
  refine List.append_inj_right K.caller ?_
  simp only [argRegions, buildReads, K.trace, List.length_append, List.length_cons, List.length_nil]

include hreads in
/-- A word of the execution is the same at the two starts. -/
theorem StartKept.exec_word {o : Nat} (ho : o + 8 ≤ 296) :
    wordOf m1.dmem (Statement.Commit.off (proveBuildLoc.exec m0) o) 8 =
      wordOf m0.dmem (Statement.Commit.off (proveBuildLoc.exec m0) o) 8 :=
  ProverAsm.Runtime.wordOf_congr fun i hi ↦ K.read_same F hreads
    ⟨(proveBuildLoc.exec m0, 296), List.mem_cons_of_mem _ (by simp [buildReads]), by
      show InRange (proveBuildLoc.exec m0) 296 (proveBuildLoc.exec m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)⟩

include hreads hr in
/-- The frame's slots have the same values at the two starts. -/
theorem StartKept.slots : proveBuildLoc.slots m1 = proveBuildLoc.slots m0 := by
  have hw : ∀ o, o + 8 ≤ 296 → wordOf m1.dmem (Statement.Commit.off (BitVec.ofNat 64 (frameWord m0 192)) o) 8 =
      wordOf m0.dmem (Statement.Commit.off (BitVec.ofNat 64 (frameWord m0 192)) o) 8 := fun _ ho ↦
    K.exec_word F hreads ho
  simp only [proveBuildLoc, frameAt_regs hr, reg_regs hr, K.word_same F hreads hr (o := 192) (by decide),
    hw 288 (by decide), hw 280 (by decide)]

include hreads hg ha hr in
/-- **The end from the moved start is the end from the build's own start.** -/
theorem EndAt.back (hd : σ0.tls 0 = tb) (hd1 : σ1.tls 0 = tb)
    (hh : Keeps σ0 1 pool wp0 (coldScratch tb off line) a hold m0)
    (E : EndAt rt₀ S σ1 σ' T p wp tb off sc' a2 W Q iv pi w hold bs m1 m') :
    EndAt rt₀ S σ0 σ' T p wp tb off sc' a W Q iv pi w hold bs m0 m' := by
  have hrsp := rspOf_regs hr
  have hlay := K.layout
  have hsl := K.slots F hreads hr
  have hgp : gPowBlocks m1.dmem = gPowBlocks m0.dmem := gPowBlocks_same fun i hi ↦ K.tables _ (inRange_offset hi)
  have hw : proveBuildLoc.witness m1 = proveBuildLoc.witness m0 := frameAt_regs hr _
  have hst : LateState rt₀ (imageM m0) S σ' T p wp (tb + addrOf workerIdDtpoffLabel) sc' W.q.toList Q.1.toNat m' :=
    { E.state with
      image := { E.state.image with
        same := fun q hq ↦ (E.state.image.same q hq).trans (K.fixed q hq).1 } }
  have htb : ∀ q, InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks m0.dmem) q →
      m'.dmem.get? q = m0.dmem.get? q := by
    intro q hq
    refine (E.tablesBytes q (by rw [hgp]; exact hq)).trans ?_
    obtain ⟨r, hr, hx⟩ := hq
    rcases List.mem_cons.mp hr with rfl | hr
    · exact K.tables q hx
    · exact K.same q (F.firm_live (gPow_live F.tables hr) hx fun h ↦ K.goneTables q h ⟨r, hr, hx⟩)
  have hhd : ∀ b ∈ hold, b ∈ σ0.live ∧ b ∉ bs ∧ b ∈ σ'.live ∧
      ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m0.dmem.get? q := fun b hb ↦
    let ⟨_, h2, h3, h4⟩ := E.held b hb
    ⟨hh.live b hb, h2, h3, fun q hq ↦ (h4 q hq).trans (K.same q (hh.firm F hg ⟨b, hb, hq⟩))⟩
  have hrg : RegsAt proveBuildLoc.regs m0 m' := fun x hx ↦ (E.regs x hx).trans (by
    simp only [proveBuildLoc, List.mem_singleton] at hx
    subst hx
    exact reg_regs hr .r12)
  have hlf := E.layoutFree
  have hls := E.layoutSame
  have hwo := E.witnessOff
  have how := E.owned
  have hiv := E.seedIv
  have hsz := E.sizes
  rw [hlay] at hlf hls
  rw [hw] at hwo how
  rw [reg_regs hr] at hiv hsz
  rcases ha with rfl | rfl
  all_goals exact {
    build := E.build
    rsp := E.rsp.trans hrsp
    regs := hrg
    slots := hsl ▸ E.slots
    state := hst
    main := (E.main.trans hd1).trans hd.symm
    places := E.places
    placed := E.placed
    file := E.file
    loader := E.loader
    image := E.image
    tables := E.tables
    built := E.built
    tablesSame := E.tablesSame.trans hgp
    tablesBytes := htb
    tablesApart := E.tablesApart
    msg := E.msg
    msgNe := E.msgNe
    msgCap := E.msgCap
    msgLen := E.msgLen
    msgStack := E.msgStack
    msgFrame := E.msgFrame
    msgOff := E.msgOff
    caps := E.caps
    witnessOff := hwo
    layoutFree := hlf
    layoutAt := E.layoutAt
    layoutSame := hls
    mu := E.mu
    lanes := E.lanes
    sizes := hsz
    owned := how
    held := hhd
    seedSlot := E.seedSlot
    seedIv := hiv
    seedPi := E.seedPi
    lateIn := E.lateIn }

include hreads ha hr in
/-- **The trace at the end**, from the build's own start. -/
theorem TraceEnd.back {cell : BitVec 64} {msg : List LeanVM.Parameters.K}
    (E : TraceEnd S σ' T p wp cell sc' a2 msg bs m1 m') : TraceEnd S σ' T p wp cell sc' a msg bs m0 m' := by
  have hs := K.trace.symm.trans E.same
  have e : proveBuildLoc.exec m1 = proveBuildLoc.exec m0 :=
    congrArg (BitVec.ofNat 64) (K.word_same F hreads hr (o := 192) (by decide))
  have h3 : ∀ x : BitVec 64, Statement.Commit.off (Statement.Commit.off (Statement.Commit.off x 56) 192) 8 =
      Statement.Commit.off x 256 := fun x ↦
    (congrArg (Statement.Commit.off · 8) (ProverAsm.Runtime.add_ofNat_add x 56 192)).trans
      (ProverAsm.Runtime.add_ofNat_add x 248 8)
  have hc := E.counts
  rw [e, h3, K.exec_word F hreads (by decide), ← h3] at hc
  rcases ha with rfl | rfl
  all_goals exact { at_ := E.at_, counts := hc, now := E.now, same := hs, lend := E.lend, regions := E.regions }

end

/-! ## A runtime that owns the hole -/

section
variable {d0 : DataMem} {cell : BitVec 64}

omit [Host] in
/-- The frame's facts do not need the hole. -/
theorem frame_unhole [Kraken.Labels] {size : Nat} {rs ro : List (BitVec 64 × Nat)}
    (h : FragmentFrame (withHole σ' d0) p wp cell T sc S size rs m' ro) :
    FragmentFrame σ' p wp cell T sc S size rs m' ro := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6⟩, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, fun i hi ↦ ⟨not_own_of_withHole (h4 i hi).1, (h4 i hi).2⟩,
    ⟨s1, s2, s3, fun q hq ↦ let ⟨x1, x2, x3⟩ := s4 q hq; ⟨x1, not_own_of_withHole x2, x3⟩,
      fun hT q hq ↦ let ⟨x1, x2, x3⟩ := s5 hT q hq; ⟨x1, not_own_of_withHole x2, x3⟩, s6⟩, h6, h7, h8⟩

omit [Host] in
theorem offHeap_unhole {q : BitVec 64} (h : OffHeap (withHole σ' d0) q) : OffHeap σ' q :=
  ⟨not_own_of_withHole h.1, h.2⟩

/-- **The end with a runtime that owns the hole is the end with `rt`**, and the hole's bytes that are unmapped in `d0`
are unmapped at the end. -/
theorem EndAt.unhole (E : EndAt (holeRt rt d0) S (withHole σ0 d0) σ1 T p wp tb off sc a W Q iv pi w hold bs m0 m') :
    ∃ σ', σ1 = withHole σ' d0 ∧ EndAt rt S σ0 σ' T p wp tb off sc a W Q iv pi w hold bs m0 m' := by
  obtain ⟨σ', rfl, hrt, -⟩ := rtPre_hole E.state.rt
  exact ⟨σ', rfl, { E with
    state := { E.state with
      rt := hrt
      ready := poolReady_unhole E.state.ready
      frame := frame_unhole E.state.frame
      image := { E.state.image with heap := fun q hq ↦ offHeap_unhole (E.state.image.heap q hq) }
      itOk := ⟨{ E.state.itOk.1 with own := fun q hq ↦ not_own_of_withHole (E.state.itOk.1.own q hq) },
          E.state.itOk.2⟩ }
    places := fun hT ↦ { E.places hT with }
    placed := { E.placed with }
    image := fun r hr ↦ ⟨(E.image r hr).1, fun q hq ↦ ⟨not_own_of_withHole ((E.image r hr).2 q hq).1,
      ((E.image r hr).2 q hq).2⟩⟩
    tables := ⟨fun i hi ↦ not_own_of_withHole (E.tables.1 i hi), E.tables.2⟩
    lateIn := { E.lateIn with off := fun q hq ↦ ⟨not_own_of_withHole (E.lateIn.off q hq).1, (E.lateIn.off q hq).2⟩ } }⟩

omit [Host] in
theorem TraceEnd.unhole [Kraken.Labels] {msg : List LeanVM.Parameters.K}
    (E : TraceEnd S (withHole σ' d0) T p wp cell sc a msg bs m0 m') : TraceEnd S σ' T p wp cell sc a msg bs m0 m' :=
  { E with
    lend := { E.lend with }
    regions := regions_unhole E.regions }

end

/-! ## The joined run -/

section
variable {c : Cx} {σ : RtState}

/-- **The end of the joined run, from the build's own start**: the run is with the runtime that owns the hole, unmapped
at the start (`hrt`, `hσ`), and the end is with `rt`. `hx`: the seed is off what the prover's code writes of the image.
-/
theorem Cx.Ended.back (hrt : c.rt = holeRt rt c.m0.dmem) (hσ : c.σ0 = withHole σ c.m0.dmem)
    (F : WarmStartAt (some c.n) c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a 1 c.pool c.wp0 c.sc0 c.m0)
    (hreads : RegionsApart (imageList c.tb) (buildReads proveBuildLoc c.m0)) (hd : c.σ0.tls 0 = c.tb)
    (hs : SeedIn c.S c.σ0 1 c.pool c.wp0 c.tb c.sc0 iv pi w c.m0)
    (hx : ∀ q, InRegions (seedRegions w c.m0) q → ¬ InRegions (proveImage.writable ++ proveImage.cells c.tb) q)
    (hrate : 1 ≤ (reg c.m0 .r13).toNat ∧ (reg c.m0 .r13).toNat ≤ 4)
    (hh : Keeps c.σ0 1 c.pool c.wp0 c.sc0 c.a hold c.m0)
    (hlt : ∀ b ∈ layoutBlocks c.a.layout c.m0.dmem (proveBuildLoc.layout c.m0),
      b ∉ traceBlocks c.m0.dmem (Statement.Commit.off (proveBuildLoc.exec c.m0) 56))
    {cut m' : MachineData} (hQ : StackAt Q m') (E : c.Ended cut m') :
    ∃ σ' T p wp sc W, EndAt rt c.S σ σ' T p wp c.tb c.off sc c.a W Q iv pi w hold
        (traceBlocks m'.dmem (frameAt m' 536)) c.m0 m' ∧
      TraceEnd c.S σ' T p wp c.cell sc c.a W.q.toList (traceBlocks m'.dmem (frameAt m' 536)) c.m0 m' ∧
      sc.tbs 0 = c.tb ∧ sc.off = c.off ∧ T = c.n ∧ HoleKept c.m0 m' := by
  obtain ⟨rt₀, σ1, T, p, wp, sc, a1, m1, St, hB, -⟩ := E
  obtain ⟨a2, gone, ha, ⟨i, rfl⟩, hg, -, W1, K⟩ := St.kept
  have hr := St.regs
  obtain ⟨σ2, lines, hE⟩ := BuildPostRt32.toEnd hB
  have hR := build_rt W1.buildPre hE
  rw [hrt] at hR
  obtain ⟨_, -, -, hn⟩ := rtPre_hole hR
  have hU : HoleUnmapped m'.dmem := fun q hq ↦ hn q ⟨hq, F.hole q hq⟩
  obtain ⟨w', E, D⟩ := W1.endAt hE (fun q hq _ ↦ hU q hq) hQ (K.seed F hreads hr hs hx) (by
      rw [reg_regs hr]; exact hrate)
    (K.keeps F hg ha hh) (by
      rw [K.layout, K.trace]
      rcases ha with rfl | rfl <;> exact hlt)
  have E := EndAt.back F hreads K hg ha hr hd St.main hh E
  have D := D.back F hreads K ha hr
  rw [hrt, hσ] at E
  obtain ⟨σ', rfl, E2⟩ := E.unhole
  exact ⟨σ', T, p, wp, _, w', E2, D.unhole, W1.tbs, St.off, St.count, fun q hq _ ↦ hU q hq⟩

end

end

#guard_axioms StartKept.keeps
#guard_axioms StartKept.seed
#guard_axioms EndAt.back
#guard_axioms EndAt.unhole
#guard_axioms Cx.Ended.back

end ProverAsm.Contract.Prove.EntryImage
