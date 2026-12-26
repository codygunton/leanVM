module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe

/-!
# `segments::run` by its cuts (x86-64): `Sofar` across a run that gives back blocks

`Sofar.free` for a list of blocks `bs` of the function's own, given back by callees that free more
than one block (`drop_glue`): the run is one `Frame` that wrote only the call's scratch stack and
gave the runtime the bytes of `bs`, its live blocks swapped for none (`LiveSwap σ σ' bs []`).

- `RunEnv.frees`, `ObjsHeld.frees`: the callees' environment and the objects after it, none of `bs` a
  block of the objects'.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame runRoData)
open ProverX64V3Clmul.Execute.WalkMem (roData constRegs links_words)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.get_eq isNone_of_kept not_isNone_of_isSome
  apart_of_pairwise)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart' Apart.symm)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' bs : List Region} {tb : Option GPowHdr}
  {d d' : DataMem}

/-- **The callees' environment with the runtime at `σ'`**, memory fixed, when `σ'` owns none of the
bytes the environment is about (`RunFoot`, the workers' kit's) and `TABLE`'s blocks are live. -/
theorem RunEnv.swapOn (h : RunEnv c σ tb d)
    (hno : ∀ q, RunFoot c tb q ∨ InRegions c.KS.ro q ∨ c.KS.reads q → ¬ σ'.own q)
    (hlt : ∀ g, tb = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∈ σ'.live) : RunEnv c σ' tb d := by
  obtain ⟨hl, hf, hfa⟩ := h.consts.1
  have f5 : ∀ q, ConstByte q → ¬ σ'.own q := fun q hq ↦
    hno q (.inl (.inr (.inr (.inr (.inr (.inl hq))))))
  refine ⟨h.shared, fun q hq ↦ ?_, h.jt, h.wconsts, h.roTable, h.constsTable, fun r hr ↦ ?_,
    ⟨⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1, fun i hi ↦
        f5 _ (.inl ⟨l, hlm, inRange_off0 hi⟩)⟩,
      hf, hfa.1, hfa.2.1, fun i hi ↦ f5 _ (.inr (inRange_off0 hi))⟩, h.consts.2.1,
      ⟨h.consts.2.2.1.1, h.consts.2.2.1.2.1, fun i hi ↦
        hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi))))))))⟩, h.consts.2.2.2⟩,
    ⟨DlogTableAt.swap h.table.1 (fun q ⟨r, hr, hin⟩ ↦ ?_) hlt, h.table.2.1, h.table.2.2⟩,
    ⟨⟨h.errConsts.1.1, fun r hr ↦ ⟨(h.errConsts.1.2 r hr).1, (h.errConsts.1.2 r hr).2.1, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨r, hr, inRange_off0 hi⟩))))))))⟩⟩,
      h.errConsts.2⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h1, -, h3, h4⟩ := h.readsOk q hq
    exact ⟨h1, hno q (.inl (.inl hq)), h3, h4⟩
  · obtain ⟨h1, h2, h3, -⟩ := h.ro r hr
    exact ⟨h1, h2, h3, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inl ⟨r, hr, inRange_off0 hi⟩)))))⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hno q (.inl (.inr (.inl (.inl hin))))
  · obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := h.runRo q hq
    refine ⟨⟨h1, h2, h3, fun i hi ↦
      hno _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨q, hq, ?_⟩))))))))⟩, h4⟩
    rw [runRoData_len q hq]
    exact inRange_off0 hi
  · obtain ⟨h1, -, h3⟩ := h.kitSafe q hq
    exact ⟨h1, hno q (.inr hq), h3⟩

/-- **The objects with the runtime after the blocks `bs` are given back**, memory fixed: it owns also
their bytes (`hown`), which the objects do not read (`hoff`); the live blocks are the same but `bs`
(`hl1`, `hl2`), none of the objects' or `TABLE`'s. As `ObjsHeld.swap`. -/
theorem ObjsHeld.swapOffs {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ InRegions bs q)
    (hl1 : ∀ x ∈ σ.live, x ∉ bs → x ∈ σ'.live) (hl2 : ∀ x ∈ σ'.live, x ∈ σ.live)
    (hbl : ∀ x ∈ bl, x ∉ bs) (htb : ∀ g, tb = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∉ bs)
    (hoff : ∀ q, ObjsFoot c tb d bl q → ¬ InRegions bs q) : ObjsHeld c σ' tb d w es bl := by
  obtain ⟨hm, hs', ent, hc, pcs, rh, hk, hM, hR, hE, h240, hRS, hV, hH, hbe, hEG⟩ := ho
  have hmb : ∀ x ∈ hm.blocks (gless w.1), x ∈ bl := fun x hx ↦ by
    rw [hbe]
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl hx)))
  refine ⟨hm, hs', ent, hc, pcs, rh, hk, ?_, hR, hE, h240, hRS, hV, hH, hbe, ?_⟩
  · refine hM.frame (d' := d) (fun _ h ↦ h) (fun _ _ ↦ rfl)
      (fun x hx ↦ hl1 x (hM.live x hx).1 (hbl x (hmb x hx)))
      (fun g hg x hx ↦ hl1 x ?_ (htb g hg x hx)) (fun x hx hnx ↦ absurd (hl2 x hx) hnx) hown
      fun q hq ↦ ⟨fun hf ↦ ?_, fun ht ↦ hoff q (.inr (.inr (.inr (.inr (.inr (.inl ht)))))) hq⟩
    · subst hg
      exact ((tableBlocks_live hM.table) x hx).1
    · rcases hf with ⟨r, hr, hin⟩ | ⟨hz, hin⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hoff q (.inl hin) hq
        · exact hoff q (.inr (.inr (.inr (.inl ⟨r, hmb r hr, hin⟩)))) hq
      · obtain ⟨h1, h2⟩ := links_words hM.full
        rw [hz] at h2
        exact hoff q (.inr (.inr (.inr (.inr (.inr (.inr ⟨hm.ctrl, h1, h2, hin⟩)))))) hq
  · intro ctrl h1 h2
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1 h2
    refine ⟨a1, a2, fun q hq hoq ↦ ?_, a4, fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hin⟩ := id hq
      rw [List.mem_singleton] at hr
      subst hr
      rcases hown q hoq with h | h | h
      · exact a3 q hq h
      · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
        refine isSome_isNone ?_ h
        rw [a2 i (by simpa using hi)]
        rfl
      · exact hoff q (.inr (.inr (.inr (.inr (.inr (.inr ⟨ctrl, h1, h2, hin⟩)))))) h
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact a5 _ (List.mem_append_left _ List.mem_cons_self)
        · exact a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hl2 r hr)))
      · exact a5 _ (List.mem_append_right _ hr)

/-- What the callees' environment reads: read-only bytes, `TABLE`'s memory or the `Mem`'s plan word. -/
theorem RunFoot.ro {p : BitVec 64} (hp : RunFoot c tb p) :
    RoByte c p ∨ TableMem tb p ∨ InRange (c.ma + 728#64) 8 p := by
  have img : ∀ {r : Region}, r ∈ roData ++ constRegs ++ errConstRegions ++
      ProverAsm.Statement.tableRegions runRoData → InRange r.1 r.2 p → RoByte c p := fun hr hin ↦
    .inl ⟨_, List.mem_append_left _ hr, hin⟩
  rcases hp with hp | hp | hp | ⟨q, hq, hp⟩ | (⟨l, hl, hp⟩ | hp) | hp | ⟨r, hr, hp⟩ | ⟨q, hq, hp⟩
  · exact .inl (.inr (.inl hp))
  · exact .inr (.inl hp)
  · exact .inr (.inr hp)
  · exact .inl (img (r := q) (by simp [hq]) hp)
  · exact .inl (img (r := (addrOf l, 16)) (by
      simp only [constRegs, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr (.inl ⟨l, hl, rfl⟩)))) hp)
  · exact .inl (img (r := (addrOf Field.Inv.frobLabel, 6144)) (by simp [constRegs]) hp)
  · exact .inl (img (r := (addrOf vtableLabel + 32#64, 8)) (by simp [constRegs]) hp)
  · exact .inl (img (r := r) (by simp [hr]) hp)
  · exact .inl (img (r := (addrOf q.1, q.2.length))
      (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) hp)

/-- **The function's blocks hold nothing the callees' environment reads.** -/
theorem runFoot_off (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {p : BitVec 64} (hp : RunFoot c tb p) : ¬ InRegions bs p := by
  rcases hp.ro with hp | hp | hp
  · exact fun ⟨b, hbs, hin⟩ ↦ (h.ro_quiet hp).2.2.2
      (.inr ⟨b, List.mem_append_right _ (hb b hbs), hin⟩)
  · exact (table_off_blocks h henv hb hp).2.2
  · rintro ⟨b, hbs, hin⟩
    have hbl := h.live_of_lv (hb b hbs)
    refine not_inRange_of_apart' (h.objsLive (c.ma, WalkMem.memBytes) (by simp [objRegions]) b hbl)
      (hL.objs_noWrap _ (by simp [objRegions])) (h.apart.2.2 b hbl).2.1 ?_ hin
    obtain ⟨i, hi, rfl⟩ := InRange.exists hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (show 728 + i < 768 by omega)

/-- **The callees' environment after giving back `bs`**, blocks of the function's own that hold none of the
workers' kit's data. -/
theorem RunEnv.frees (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) (hkit : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → ¬ InRegions bs q)
    (F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) : RunEnv c σ' tb d' := by
  have hsafe : ∀ q, RunFoot c tb q ∨ InRegions c.KS.ro q ∨ c.KS.reads q →
      Safe c σ d q ∧ ¬ InRegions bs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact ⟨RunFoot.safe hL h henv hq, runFoot_off hL h henv hb hq⟩
    · exact ⟨henv.kit_safe hq, hkit q hq⟩
  refine (henv.swapOn (fun q hq ho ↦ ?_) fun g hg x hx ↦ ?_).agree F.1 fun q hq ↦ ?_
  · obtain ⟨hs, hn⟩ := hsafe q hq
    rcases F.2.2.2.2.1 q ho with h' | h' | h'
    · exact hs.1.1 h'
    · exact not_isNone_of_isSome hs.1.2 h'
    · exact hn h'
  · refine (mem_of_swap hlive x).mpr ⟨(tableBlocks_live (hg ▸ henv.table.1) x hx).1, fun e ↦ ?_⟩
    exact not_apart_self (h.apart.2.2 x (h.live_of_lv (hb x e))).2.2.2.2.1
      ((h.fresh x (hb x e) x (List.mem_singleton_self _)).2 g hg x hx)
  · obtain ⟨hs, hn⟩ := hsafe q (.inl hq)
    exact F.get_eq hs.1.1 (fun h' ↦ hs.2 (scratch_stk h')) hn hs.1.2

/-- **The objects after giving back `bs`**, blocks of the function's own, none the objects' `bl`. -/
theorem ObjsHeld.frees (hL : Layout c) (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d)
    (hb : ∀ b ∈ bs, b ∈ lv) {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (ho : ObjsHeld c σ tb d w es bl)
    (hbl : ∀ x ∈ bl, x ∈ σ.live) (hn : ∀ x ∈ bl, x ∉ bs)
    (F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs []) : ObjsHeld c σ' tb d' w es bl := by
  have hbσ := fun (b : Region) (hbs : b ∈ bs) ↦ h.live_of_lv (hb b hbs)
  have hnw := fun (b : Region) (hbs : b ∈ bs) ↦ (h.apart.2.2 b (hbσ b hbs)).2.1
  have obj : ∀ r ∈ objRegions c, ∀ p, InRange r.1 r.2 p → ¬ InRegions bs p :=
    fun r hr p hp ⟨b, hbs, hin⟩ ↦ not_inRange_of_apart' (h.objsLive r hr b (hbσ b hbs))
      (hL.objs_noWrap r hr) (hnw b hbs) hp hin
  -- what the objects read is in none of `bs`
  have hoff : ∀ p, ObjsFoot c tb d bl p → ¬ InRegions bs p := fun p hp ↦ by
    rcases hp with hp | hp | hp | ⟨r, hr, hp⟩ | hp | hp | ⟨ctrl, h1, h2, hp⟩
    · exact obj (c.ma, WalkMem.memBytes) (by simp [objRegions]) p hp
    · exact obj (c.ra, SegRun.runBytes) (by simp [objRegions]) p hp
    · exact obj (c.la, 24) (by simp [objRegions]) p hp
    · rintro ⟨b, hbs, hin⟩
      exact not_inRange_of_apart' (apart_of_pairwise h.apart.2.1 (hbl r hr) (hbσ b hbs)
        fun e ↦ hn r hr (e ▸ hbs)) (h.apart.2.2 r (hbl r hr)).2.1 (hnw b hbs) hp hin
    · exact runFoot_off hL h henv hb (.inl hp)
    · exact runFoot_off hL h henv hb (.inr (.inl hp))
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hEG⟩ := ho
      obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
      rintro ⟨b, hbs, hin⟩
      exact not_inRange_of_apart' (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _
        (hbσ b hbs)))) a1 (hnw b hbs) hp hin
  refine (ho.swapOffs (bs := bs) F.2.2.2.2.1 (fun x hx hnx ↦ (mem_of_swap hlive x).mpr ⟨hx, hnx⟩)
    (fun x hx ↦ ((mem_of_swap hlive x).mp hx).1) hn (fun g hg x hx e ↦ ?_) hoff).agree F.1
    fun p hp ↦ ?_
  · exact not_apart_self (h.apart.2.2 x (hbσ x e)).2.2.2.2.1
      ((h.fresh x (hb x e) x (List.mem_singleton_self _)).2 g hg x hx)
  · have hs := ObjsFoot.safe hL h henv ho hbl hp
    exact F.get_eq hs.1.1 (fun h' ↦ hs.2 (scratch_stk h')) (hoff p hp) hs.1.2

end

#guard_axioms Sofar.frees
#guard_axioms RunEnv.frees
#guard_axioms ObjsHeld.frees

end ProverX64V3Clmul.Execute.SegRun.Top
