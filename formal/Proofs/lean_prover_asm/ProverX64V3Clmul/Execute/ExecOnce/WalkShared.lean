module

public import ProverX64V3Clmul.Execute.ExecOnce.SegRunPost
public import ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `walk::<Mem>` in the shared memory's words (x86-64)

`walk::<Mem>` dispatches nothing, and its contract (`WalkMemPost`) speaks of `TABLE` alone. `execute_once` reads the return of its serial call as that of `segments::run`.

- **`walk_shared`**: `WalkMemPost` gives `SegRunStep`. The walk may build `TABLE`; the rest of the shared memory is as it was.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Model.Execute (Plan WalkState Stop)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew tableLabel tableBytes)
open ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Semantics (LeanIsaProgram)

public section

/-- `TABLE`'s bytes after a call that may build it: the old ones, or those of the blocks that it built. -/
theorem tableMem_step [Kraken.Labels] {t t' : Option GPowHdr} (h : TableStep t t') {p : BitVec 64} (hp : TableMem t' p) : TableMem t p ∨ InRegions (tableNew t t') p := by
  rcases hp with hp | ⟨g, rfl, hp⟩
  · exact .inl (.inl hp)
  · cases t with
    | none => exact .inr hp
    | some g0 => exact .inl (.inr ⟨g0, rfl, by
        have := h rfl
        cases this
        exact hp⟩)

theorem tableMem_mono [Kraken.Labels] {t t' : Option GPowHdr} (h : TableStep t t') {p : BitVec 64} (hp : TableMem t p) : TableMem t' p := by
  rcases hp with hp | ⟨g, rfl, hp⟩
  · exact .inl hp
  · rw [h rfl]
    exact .inr ⟨g, rfl, hp⟩

variable [Host] {tb cell : BitVec 64} {off S T : Nat} {σs r : RtState} {ms m m' : MachineData} {w0 : DataMem} {H1 : BitVec 64 → Prop} {rt : Runtime} {K : MemWalkKit}
  {plan : Plan} {prog : LeanIsaProgram} {s : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {stop : Stop} {bl : List Region} {t : Option GPowHdr}

/-- **`walk::<Mem>`'s return in the shared memory's words**: the step, and the walk's result. -/
theorem walk_shared (hpre : WalkMemPre K rt (S + 2448) r plan prog s es stop bl t m) (h1 : (onceVocab tb cell off σs ms w0).whole.Sh.At r m.dmem H1)
    (hT : TopologyAt T m.dmem) (hoff : ∀ q, HeldMem r H1 q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
    (h : WalkMemPost K rt (S + 2448) r plan prog s es stop bl m m') :
    ∃ r' H1' bl' eb, SegRunStep (onceVocab tb cell off σs ms w0).whole rt S r r' H1 H1' T bl (bl' ++ eb) m m' ∧
      (match (ProverAsm.Model.Execute.walk plan stop s.2.2 s.1 s.2.1 : Except ProverAsm.Model.Execute.ExecError
          (Bool × ProverAsm.Model.Execute.Mem GPow × ProverAsm.Model.Execute.Run × Array LeanVM.Semantics.KeccakState)) with
        | .ok (_, m1, r1, ks1) => eb = [] ∧
            ObjsAt K m'.dmem (reg m .rdx) (reg m .rcx) (reg m .r8) (m1, r1, ks1) (es ++ ProverAsm.Model.Execute.walkEmits plan prog stop s.2.2 s.1 s.2.1) bl' ∧
            WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1) ∧ WordAt m'.dmem (reg m .rcx + 40#64) 8 plan.prog.size
        | .error _ => True) := by
  obtain ⟨⟨r', bl', eb, tn, t', hp, hdf, hown, hsw, hdj, hhand, htab, hres⟩, hhole⟩ := h
  have eS : S + 2448 + walkFrame = S + segRunFrame := by
    show S + 2448 + walkFrame = S + (2448 + walkFrame)
    omega
  rw [eS] at hp hhand
  obtain ⟨hr1, hkT⟩ := id h1
  obtain ⟨Ha, Hb, hra, ⟨t0, hta, hHb, hoffb⟩, hdis, hHab⟩ := id hr1
  obtain ⟨⟨M, hrs, hHa⟩, hoffa, -, -⟩ := id hra
  obtain ⟨ht1, ht2, rfl, ht4⟩ := htab t0 hta
  obtain ⟨hsave, hinv, hla', hsame, -, hgot', hth⟩ := id hp
  have hla := hpre.rt.2.2.1
  -- a block of the call's is written, and its bytes are not held
  have blW : ∀ {q}, InRegions bl q → WalkW m bl q := fun ⟨b, hb, hq⟩ ↦ ⟨b, List.mem_append_right _ hb, hq⟩
  have held : ∀ q, H1 q → (m.dmem.get? q).isSome ∧ ¬ r.own q ∧ ¬ InRegions bl q ∧ ¬ WalkW m bl q ∧ ¬ scratchRet m (S + segRunFrame) q := fun q hq ↦
    have h2 := (onceVocab tb cell off σs ms w0).whole.Sh.off h1 q hq
    ⟨h2.1, h2.2.1, fun hx ↦ (hoff q (.inl hq)).2 (blW hx), (hoff q (.inl hq)).2, (hoff q (.inl hq)).1⟩
  -- the bytes of the blocks that the call names
  have new : ∀ b ∈ bl' ++ eb ++ tableNew t0 t', ∀ q, InRange b.1 b.2 q → r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact (hhand b hb).elim (fun hx ↦ .inr (.inr ⟨b, hx, hq⟩)) fun hx ↦ (hx.2.2 i hi).1
  have new_off : ∀ {q}, H1 q → ¬ (r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) := fun {q} hq hx ↦ by
    obtain ⟨a1, a2, a3, -⟩ := held q hq
    exact hx.elim a2 fun hx ↦ hx.elim (fun hx ↦ isNone_absurd a1 hx) a3
  have tnew : ∀ {q}, InRegions (tableNew t0 t') q → r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun {q} ⟨b, hb, hq⟩ ↦ new b (List.mem_append_right _ hb) q hq
  have src : ∀ {q}, r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q → Source r m (segRunFrees (onceVocab tb cell off σs ms w0).whole r H1 bl m) q := fun hq ↦
    hq.imp_right (·.imp_right fun ⟨b, hb, hx⟩ ↦ ⟨b, .inl hb, hx⟩)
  have inA : ∀ {q}, Ha q → H1 q := fun hq ↦ (hHab _).mpr (.inl hq)
  have inT : ∀ {q}, TableMem t0 q → H1 q := fun hq ↦ (hHab _).mpr (.inr ((hHb _).mpr hq))
  have aT : ∀ {q}, Ha q → ¬ TableMem t' q := fun {q} hq hx ↦
    (tableMem_step ht2 hx).elim (fun hx ↦ hdis q hq ((hHb q).mpr hx)) fun hx ↦ new_off (inA hq) (tnew hx)
  -- the ready state is as it was
  have sameA : ∀ q, Ha q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hsame q fun hx ↦ by
    obtain ⟨a1, a2, -, a4, a5⟩ := held q (inA hq)
    rcases hx with hx | hx | (hx | hx) | hx
    · exact a2 hx
    · exact a5 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact a4 hx
    · exact aT hq hx
    · exact isNone_absurd a1 hx
  have liveOld : ∀ b ∈ r.live, ∀ q, H1 q → InRange b.1 b.2 q → b ∈ r'.live := fun b hb q hq hin ↦
    (hsw b).mpr (.inl ⟨hb, fun hx ↦ (held q hq).2.2.1 ⟨b, hx, hin⟩⟩)
  have hra' : (readyShared tb cell off σs ms).At r' m'.dmem Ha := by
    refine (readyShared tb cell off σs ms).step hra hth hla' sameA (fun q hq hx ↦ new_off (inA hq) (hown q hx)) (fun b hb ⟨q, hq, hin⟩ ↦ liveOld b hb q (inA hq) hin) fun b hb ↦ ?_
    rcases (hsw b).mp hb with hb | hb
    · exact .inl hb.1
    · exact .inr fun ⟨q, hq, hin⟩ ↦ new_off (inA hq) (new b hb q hin)
  have hrt' : RtAt rt r' m'.dmem := ⟨hinv, hla', hgot'⟩
  have offT : ∀ q, TableMem t' q → (m'.dmem.get? q).isSome ∧ ¬ r'.own q ∧ GotApart q 1 := fun q hq ↦ by
    obtain ⟨c1, c2, c3, c4, c5⟩ := id ht1
    rcases hq with hq | ⟨g, rfl, b, hb, hin⟩
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ⟨c1 i hi, c3 _ ⟨_, List.mem_singleton_self _, hq⟩, c4.at_byte hq⟩
    · obtain ⟨-, -, -, hbl, -⟩ := c5
      exact live_off hrt' (hbl b hb).1 hin
  let H1' : BitVec 64 → Prop := fun q ↦ Ha q ∨ TableMem t' q
  have hstate : (readyVocab tb cell off σs ms).Sh.At r' m'.dmem H1' := ⟨Ha, TableMem t', hra', ⟨t', ht1, fun _ ↦ Iff.rfl, offT⟩, fun q hq hx ↦ aT hq hx, fun _ ↦ Iff.rfl⟩
  have from' : ∀ {q}, H1' q → H1 q ∨ (r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q) := fun hq ↦
    hq.elim (fun hq ↦ .inl (inA hq)) fun hq ↦ (tableMem_step ht2 hq).imp inT tnew
  -- a built `TABLES`, the count and the pool
  have hkT' : TablesKept w0 r' m'.dmem H1' := by
    refine ⟨fun hb ↦ ?_, .of_state hstate (hkT.2.words.trans (hrs.wordsStay fun q hq ↦ sameA q ((hHa q).2 hq)))⟩
    obtain ⟨k1, k2⟩ := hkT.1 hb
    have eg : gPowBlocks m.dmem = gPowBlocks w0 := gPowBlocks_same fun i hi ↦ (k1 _ (.inl (inRange_offset hi))).2
    have tA : ∀ p, TablesMem w0 p → Ha p := fun p hp ↦ (hHa p).mpr (hp.symm.imp (fun hx ↦ hrs.tablesMem p (eg ▸ hx)) (stat_ready (l := (gPowTablesLabel, 56)) (by decide +kernel)))
    exact ⟨fun p hp ↦ ⟨.inl (tA p hp), (sameA p (tA p hp)).trans (k1 p hp).2⟩, fun b hb ↦
      ⟨liveOld b (k2 b hb).1 b.1 (k1 b.1 (.inr ⟨b, hb, inRange_self (k2 b hb).2⟩)).1 (inRange_self (k2 b hb).2), (k2 b hb).2⟩⟩
  -- a live block at the end that has a held byte
  have liveHeld : ∀ b ∈ r'.live, Meets H1' b → (b ∈ r.live ∧ Meets H1 b) ∨ ∀ q, InRange b.1 b.2 q → r.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q :=
    fun b hb ⟨q, hq, hin⟩ ↦ by
      rcases (hsw b).mp hb with ⟨hb, hn⟩ | hb
      swap
      · exact .inr (new b hb)
      refine .inl ⟨hb, q, (from' hq).resolve_right fun hx ↦ ?_, hin⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      rcases hx with hx | hx | ⟨c, hc, hx⟩
      · exact hla.1 b hb i hi hx
      · exact isNone_absurd ((hla.2.2 b hb).1 i hi) hx
      · exact hn (liveApart_eq hla hb (hpre.live c hc).1 hin hx ▸ hc)
  have grow : ∀ q, HeldMem r' H1' q → HeldMem r H1 q ∨ Source r m (segRunFrees (onceVocab tb cell off σs ms w0).whole r H1 bl m) q := fun q hq ↦ by
    rcases hq with hq | ⟨b, hb, hm, hin⟩
    · exact (from' hq).imp .inl src
    · exact (liveHeld b hb hm).imp (fun hx ↦ .inr ⟨b, hx.1, hx.2, hin⟩) fun hx ↦ src (hx q hin)
  have wr : ∀ {q}, WalkW m bl q ∨ TableMem t' q → (WalkW m bl q ∨ HeldMem r H1 q ∨ ∃ b, segRunFrees (onceVocab tb cell off σs ms w0).whole r H1 bl m b ∧ InRange b.1 b.2 q) ∨
      r.own q ∨ (m.dmem.get? q).isNone := fun {q} hq ↦ by
    rcases hq with hq | hq
    · exact .inl (.inl hq)
    · rcases tableMem_step ht2 hq with hq | hq
      · exact .inl (.inr (.inl (.inl (inT hq))))
      · rcases tnew hq with hq | hq | hq
        · exact .inr (.inl hq)
        · exact .inr (.inr hq)
        · exact .inl (.inl (blW hq))
  refine ⟨r', H1', bl', eb, {
    step := {
      post := ⟨⟨hsave.1, fun q hq ↦ hsave.2 q fun hx ↦ hq (hx.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, .inl hb, hin⟩)⟩, hinv, hla', fun q hq ↦ hsame q fun hx ↦ hq ?_, fun q hq ↦
        (hown q hq).imp_right (·.imp_right fun hx ↦ .inl (blW hx)), hgot'⟩
      own := fun q hq ↦ src (hown q hq)
      live := fun b hb ↦ ((hsw b).mp hb).imp (·.1) fun hx i hi ↦ src (new b hx _ (inRange_offset hi))
      keeps := fun b hb hn ↦ (hsw b).mpr (.inl ⟨hb, fun hx ↦ hn (.inl hx)⟩)
      df := hdf
      hole := hhole
      state := ⟨hstate, hkT'⟩
      grow := grow
      next := grow
      nextFrees := fun b hb ↦ (liveHeld b hb.1 hb.2).imp .inr fun hx i hi ↦ src (hx _ (inRange_offset hi)) }
    threads := ⟨congrFun hth.1 0, fun hu ↦ ⟨hth, fun hu' ↦ hu (ProverAsm.Runtime.WordAt.of_agree hu' fun i hi ↦ ?_)⟩⟩
    topo := ProverX64V3Clmul.Runtime.TopologyAt.of_agree hT fun i hi ↦ sameA _ ((hHa _).mpr (.inr (stat_ready (l := (topologyLabel, 24)) (by decide +kernel)
      (inRange_offset (by unfold topoBytes at hi; omega)))))
    out := ⟨?_, fun b hb ↦ ?_⟩
    apart := ⟨fun b hb ↦ hdj.1 b (List.mem_append_left _ hb), (List.pairwise_append.mp hdj.2).1⟩
    stack := fun b hb i hi hx ↦ ?_ }, ?_⟩
  · rcases hx with hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · rcases wr hx with hx | hx | hx
      · exact .inr (.inr (.inl hx))
      · exact .inl hx
      · exact .inr (.inr (.inr hx))
    · exact .inr (.inr (.inr hx))
  · rw [ProverAsm.Runtime.add_ofNat_add]
    exact (sameA _ ((hHa _).mpr (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) (inRange_offset (by show 8 + i < 16; omega)))))).symm
  · refine (List.pairwise_append.mp hdj.2).1.imp_of_mem fun {a b} ha hb hap e ↦ ?_
    subst e
    have := (hla'.2.2 a ((hsw a).mpr (.inr (List.mem_append_left _ ha)))).2.2.2.2.1
    unfold Apart at hap
    omega
  · have hl := (hsw b).mpr (.inr (List.mem_append_left _ hb))
    refine ⟨(hla'.2.2 b hl).2.2.2.2.1, hl, fun ⟨q, hq, hin⟩ ↦ ?_, fun i hi ↦ src (new b (List.mem_append_left _ hb) _ (inRange_offset hi))⟩
    have hn := new b (List.mem_append_left _ hb) q hin
    rcases hq with hq | hq
    · exact new_off (inA hq) hn
    · rcases tableMem_step ht2 hq with hq | ⟨c, hc, hx⟩
      · exact new_off (inT hq) hn
      · have hap := (List.pairwise_append.mp hdj.2).2.2 b hb c hc
        exact Fragment.not_apart (hdj.1 b (List.mem_append_left _ hb)) (hdj.1 c (List.mem_append_right _ hc)) hin hx hap
  · rcases hhand b (List.mem_append_left _ hb) with hb' | hb'
    · have := (hpre.wOk _ (blW ⟨b, hb', inRange_offset hi⟩)).2.1
      rw [eS] at this
      exact this hx
    · exact (hb'.2.2 i hi).2.2 hx
  · revert hres
    rcases ProverAsm.Model.Execute.walk plan stop s.2.2 s.1 s.2.1 with e | ⟨b, m1, r1, ks1⟩
    · exact fun _ ↦ trivial
    · exact fun hres ↦ ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.2.2.2.1⟩

end

#guard_axioms walk_shared

end ProverX64V3Clmul.Execute.ExecOnce
