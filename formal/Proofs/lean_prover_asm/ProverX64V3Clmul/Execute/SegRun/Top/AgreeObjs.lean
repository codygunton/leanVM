module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Agree
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `segments::run`'s cuts (x86-64): the objects held where memory agrees

`ObjsHeld.agree`: the objects hold `w` in `d'` where `d'` agrees with `d` on what they read
(`ObjsFoot`): the `Mem`'s, the `Run`'s and the steps' `Vec`'s bytes, the objects' blocks `bl`, the
plan's shared reads (`K.reads`), `TABLE`'s memory and the links' static empty group (its control
bytes, at the address the `Mem` holds at `696` when its mask at `704` is `0`). Each part by its own
agreement
(`MemHeld.agree`, `RunAt.agree`, `K.entries_frame`, `RowSetAt.agree`, `K.held_move`); an element of
a `Vec` lies in its block (`vec_elem_in`).

`RunEnv.agree`, `ArgsEnv.agree`: the callees' environment where `d'` keeps mapped what `RunMapped` names and
agrees with `d` on the read-only data the environment reads (`RunFoot`, `ArgsFoot`): the plan's
shared reads, `TABLE`, the `Mem`'s plan word at `728`, the walk's read-only data (`roData`), the
hints' constants (`ConstByte`), the vtable's word, the error strings, the constant pools,
hashbrown's `RawTable::NEW` and the 16-byte constants of `Prediction::args`. The stack's facts do
not move:
`c.virt d'` has `c.virt d`'s registers.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)

open ProverX64V3Clmul.Execute.ExecOnce (runRoData)

open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)

public section

/-- **An element's byte of a `Vec`** (`len` elements of `size` bytes) is in the `Vec`'s block. -/
theorem vec_elem_in {d : DataMem} {a : BitVec 64} {h : VecHdr} {len size i j : Nat}
    (hv : VecHdrAt d a h len) (hi : i < len) (hj : j < size) :
    InRegions (h.block size) (h.ptr + BitVec.ofNat 64 (size * i) + BitVec.ofNat 64 j) := by
  have hcap : i + 1 ≤ h.cap.toNat := by have := hv.2.2.2; omega
  have hne : h.cap ≠ 0 := fun e ↦ by rw [e] at hcap; simp at hcap
  have hle : size * (i + 1) ≤ size * h.cap.toNat := Nat.mul_le_mul_left _ hcap
  unfold VecHdr.block
  rw [ite_eq_right hne]
  refine ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Hints.inRange_off ?_⟩
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

/-- What the objects (`ObjsHeld`, at `ma`, `ra`, `la`, blocks `bl`) read in `d`: their bytes, the
blocks, the shared reads, `TABLE`'s memory, the links' static empty group. -/
@[expose] def ObjsFoot [Kraken.Labels] (c : Ctx) (tb : Option GPowHdr) (d : DataMem)
    (bl : List Region) (p : BitVec 64) : Prop :=
  InRange c.ma WalkMem.memBytes p ∨ InRange c.ra SegRun.runBytes p ∨ InRange c.la 24 p ∨
    InRegions bl p ∨
    c.K.reads p ∨ TableMem tb p ∨
    ∃ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat ∧ WordAt d (c.ma + 704#64) 8 0 ∧
      InRange ctrl 16 p

variable [Host] {c : Ctx}

/-- **The objects held where memory agrees** on what they read (`ObjsFoot`). -/
theorem ObjsHeld.agree {σ : RtState} {tb : Option GPowHdr} {d d' : DataMem}
    {w : ProverAsm.Model.Execute.WalkState ProverAsm.Model.Hints.GPow}
    {es : List ProverAsm.Model.Trace.Emit} {bl : List Region} (h : ObjsHeld c σ tb d w es bl)
    (hag : ∀ p, ObjsFoot c tb d bl p → d'.get? p = d.get? p) :
    ObjsHeld c σ tb d' w es bl := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk', hM, hR, hE, h240, hRS, hV, hH, hbl, ⟨hEG, hAl⟩⟩ := h
  have hinR : ∀ L : List Region, (∀ r ∈ L, r ∈ bl) → ∀ p, InRegions L p →
      d'.get? p = d.get? p := fun L hL p ⟨r, hr, hin⟩ ↦
    hag p (.inr (.inr (.inr (.inl ⟨r, hL r hr, hin⟩))))
  have sub : ∀ L : List Region, (∀ r ∈ L, r ∈ hm.blocks (gless w.1) ++ hs.block 40 ++
      hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes) → ∀ r ∈ L, r ∈ bl :=
    fun L hL r hr ↦ hbl ▸ hL r hr
  have hra : ∀ o i, o + i < 288 → d'.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hag _ (.inr (.inl (ProverX64V3Clmul.Hints.inRange_off h)))
  have hma : ∀ o i, o + i < 768 → d'.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦
    hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off h))
  refine ⟨hm, hs, ent, hc, pcs, rh, hk', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbl, ⟨?_, hAl⟩⟩
  · -- the `Mem`
    refine hM.agree fun p hp ↦ ?_
    rcases hp with (⟨r, hr, hin⟩ | ⟨hz, hin⟩) | hp
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hag p (.inl hin)
      · exact hinR (hm.blocks (gless w.1)) (sub _ fun r hr ↦ by simp [hr]) p ⟨r, hr, hin⟩
    · obtain ⟨hl1, hl2⟩ := links_words hM.full
      rw [hz] at hl2
      exact hag p (.inr (.inr (.inr (.inr (.inr (.inr ⟨hm.ctrl, hl1, hl2, hin⟩))))))
    · exact hag p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  · -- the `Run`
    refine hR.agree (AgreeAt.of_inRange fun p hp ↦ hag p (.inr (.inl hp))) (fun i hi j hj ↦ ?_)
      (fun i hi j hj ↦ ?_)
    · exact hinR (hs.block 40) (sub _ fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi hj)
    · exact hinR (hc.block 4) (sub _ fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.counts hi hj)
  · -- the streams' entries and names
    exact fun i hi ↦ ⟨c.K.entries_frame d d' _ _ (hE i hi).1 fun p hp ↦
        hag p (.inr (.inr (.inr (.inr (.inl hp))))),
      (hE i hi).2.transfer (fun _ h ↦ h) fun j hj ↦ hinR (hs.block 40)
        (sub _ fun r hr ↦ by simp [hr]) _ (vec_elem_in hR.streams hi (by omega))⟩
  · -- the profile's `None`
    exact WordAt.of_agree h240 fun i hi ↦ hra 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ hra 48 i (by omega)) fun j hj i hi k hk ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    refine hinR ((rh[j]'hj).outer.block 24) (sub _ fun r hr ↦ ?_) _ (vec_elem_in hn.1 hi hk)
    have hrs : r ∈ rowSetBlocks rh := List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, by
      rw [List.getElem_zip]
      exact List.mem_append_left _ hr⟩
    simp [hrs]
  · -- the steps' `Vec`
    exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange fun p hp ↦ hag p (.inr (.inr (.inl hp))))
  · -- the steps
    refine c.K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ hra 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact hag p (.inr (.inr (.inl hp)))
    · exact hinR _ (sub _ fun r hr ↦ by
        rcases List.mem_append.mp hr with hr | hr <;> simp [hr]) p hp
  · -- the links' static empty group
    intro ctrl h1 h2
    have h1' : WordAt d (c.ma + 696#64) 8 ctrl.toNat :=
      WordAt.of_agree h1 fun i hi ↦ (hma 696 i (by omega)).symm
    have h2' : WordAt d (c.ma + 704#64) 8 0 :=
      WordAt.of_agree h2 fun i hi ↦ (hma 704 i (by omega)).symm
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, a3, a4, a5⟩
    have hi16 : i < 16 := by simpa using hi
    rw [hag _ (.inr (.inr (.inr (.inr (.inr (.inr ⟨ctrl, h1', h2',
      ProverX64V3Clmul.Hints.inRange_off0 hi16⟩))))))]
    exact a2 i hi

omit [Host] in
/-- The 16-byte constants of `Prediction::args` are 16 bytes. -/
theorem argsConsts_len : ∀ q ∈ argsConsts, q.2.length = 16 := by
  simp [argsConsts]

omit [Host] in
/-- `segments::run`'s constant pools are 16 bytes. -/
theorem runRoData_len : ∀ q ∈ runRoData, q.2.length = 16 := by
  simp [runRoData]

/-- An area stays an area where memory agrees on it. -/
theorem Area.agree {σ : RtState} {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Area c σ d a n)
    (hag : ∀ p, InRange a n p → d'.get? p = d.get? p) : Area c σ d' a n :=
  ⟨fun i hi ↦ by rw [hag _ (inRange_off0 hi)]; exact h.1 i hi, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The hints' constants stay where memory agrees on them (`ConstByte`), at the same registers. -/
theorem hintsConsts_agree {σ : RtState} {d d' : DataMem} {S : Nat}
    (h : HintsConsts σ (c.virt d) S) (hag : ∀ p, ConstByte p → d'.get? p = d.get? p) :
    HintsConsts σ (c.virt d') S := by
  obtain ⟨hl, ⟨hf, he, het⟩, hfa⟩ := h
  refine ⟨fun l hlm ↦ ?_, ⟨fun j hj i hi ↦ ?_, ⟨mapped_of_agree he.1 fun p hp ↦ hag p (.inr (.inr hp)), he.2⟩, het⟩, hfa⟩
  · obtain ⟨hb, hal, hca⟩ := hl l hlm
    exact ⟨BytesAt.of_agree hb fun i hi ↦ hag _ (.inl ⟨l, hlm,
      inRange_off0 (by simpa [Field.Inv.spillBytes] using hi)⟩), hal, hca⟩
  · refine kword_of_agree (hf j hj i hi) fun t ht ↦ hag _ (.inr (.inl ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by omega)

/-- What the callees' environment (`RunEnv`) reads in memory. -/
@[expose] def RunFoot (c : Ctx) (tb : Option GPowHdr) (p : BitVec 64) : Prop :=
  c.K.reads p ∨ TableMem tb p ∨ InRange (c.ma + 728#64) 8 p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨
    ConstByte p ∨ InRange (addrOf vtableLabel + 32#64) 8 p ∨ InRegions errConstRegions p ∨
    ∃ q ∈ runRoData, InRange (addrOf q.1) q.2.length p

/-- What the callees' environment needs mapped but does not fix: what the segment workers' kit reads
(`RunEnv.kitSafe`). -/
@[expose] def RunMapped (c : Ctx) (p : BitVec 64) : Prop :=
  InRegions c.KS.ro p ∨ c.KS.reads p

/-- What `RunMapped` names is mapped. -/
theorem RunEnv.mapped {σ : RtState} {tb : Option GPowHdr} {d : DataMem} (h : RunEnv c σ tb d) {p : BitVec 64}
    (hp : RunMapped c p) : (d.get? p).isSome := (h.kitSafe p hp).1

/-- **The callees' environment stays** where memory agrees on what it reads and keeps mapped what it
needs mapped. -/
theorem RunEnv.agree {σ : RtState} {tb : Option GPowHdr} {d d' : DataMem} (h : RunEnv c σ tb d)
    (hm : ∀ p, RunMapped c p → (d'.get? p).isSome) (hag : ∀ p, RunFoot c tb p → d'.get? p = d.get? p) :
    RunEnv c σ tb d' := by
  obtain ⟨ph, hsh, hw⟩ := h.shared
  refine ⟨⟨ph, c.K.shared_frame _ _ _ _ _ _ hsh fun p hp ↦ hag p (.inl hp),
      WordAt.of_agree hw fun i hi ↦ hag _ (.inr (.inr (.inl (inRange_off0 hi))))⟩,
    fun p hp ↦ ?_, fun k hpl ↦ jtAt_of_agree (h.jt k hpl) fun p hp ↦
      hag p (.inr (.inr (.inr (.inl hp)))),
    walkConsts_of_agree h.wconsts fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp)))),
    h.roTable, h.constsTable, fun r hr ↦ (h.ro r hr).agree fun p hp ↦ hag p (.inr (.inr (.inr (.inl ⟨r, hr, hp⟩)))),
    ⟨hintsConsts_agree h.consts.1 fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inl hp))))),
      ⟨WordAt.of_agree h.consts.2.1.1 fun i hi ↦
        hag _ (.inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi))))))), h.consts.2.1.2⟩,
      h.consts.2.2.1, h.consts.2.2.2⟩,
    ⟨DlogTableAt.of_agree h.table.1 fun p hp ↦ hag p (.inr (.inl hp)), h.table.2.1,
      h.table.2.2⟩,
    ⟨⟨errBytesAt_of_agree h.errConsts.1.1 fun p hp ↦
      hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))), h.errConsts.1.2⟩, h.errConsts.2⟩,
    fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.readsOk p hp
    exact ⟨by rw [hag p (.inl hp)]; exact h1, h2, h3, h4⟩
  · obtain ⟨ha, hb, hal⟩ := h.runRo q hq
    have hq' : ∀ p, InRange (addrOf q.1) 16 p → d'.get? p = d.get? p := fun p hp ↦
      hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨q, hq, by rwa [runRoData_len q hq]⟩)))))))
    exact ⟨ha.agree hq', BytesAt.of_agree hb fun i hi ↦
      hq' _ (inRange_off0 (by rwa [runRoData_len q hq] at hi)), hal⟩
  · obtain ⟨h1, h2, h3⟩ := h.kitSafe p hp
    exact ⟨hm p hp, h2, h3⟩

/-- What `Prediction::args`' environment (`ArgsEnv`) reads in memory. -/
@[expose] def ArgsFoot (p : BitVec 64) : Prop :=
  InRange (addrOf emptyTableLabel) 32 p ∨ ∃ q ∈ argsConsts, InRange (addrOf q.1) q.2.length p

/-- **`Prediction::args`' environment stays** where memory agrees on what it reads. -/
theorem ArgsEnv.agree {σ : RtState} {d d' : DataMem} (h : ArgsEnv c σ d)
    (hag : ∀ p, ArgsFoot p → d'.get? p = d.get? p) : ArgsEnv c σ d' := by
  refine ⟨h.table.agree fun p hp ↦ hag p (.inl hp), ⟨WordAt.of_agree h.tableWords.1 fun i hi ↦
      hag _ (.inl (inRange_off0 (by omega))), fun i hi ↦ WordAt.of_agree (h.tableWords.2 i hi)
      fun k hk ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off (by omega)))⟩,
    fun q hq ↦ ?_, h.groupPool⟩
  obtain ⟨ha, hb, hal⟩ := h.consts q hq
  exact ⟨ha.agree fun p hp ↦ hag p (.inr ⟨q, hq, by rwa [argsConsts_len q hq]⟩), BytesAt.of_agree hb fun i hi ↦
    hag _ (.inr ⟨q, hq, inRange_off0 hi⟩), hal⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
