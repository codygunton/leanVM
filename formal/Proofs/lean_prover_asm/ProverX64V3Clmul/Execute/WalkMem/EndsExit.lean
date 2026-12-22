module

public import ProverX64V3Clmul.Execute.WalkMem.EndsExitWalks
public import ProverX64V3Clmul.Execute.WalkMem.Back

/-!
# `walk::<Mem>`'s write-back (x86-64): `Pieces.exit`

From `ExitSt` (the halt's write-back at 7396, or the stop's at 7390, which joins it): the walk
(`wEx1`) puts the run's pc, `fp`, `next_free`, step count, taken streams, bytecode counts and
profile back into the `Run`, copies the loop's `RowSet` (`R + 1488`) to `R + 144`, and calls
`drop_glue::<RowSet>` on the `Run`'s placeholder, an empty `RowSet` that owns no block (its
`RowSetOk` from `RowsAt`, `rowSetFree` and `rowSetReads` empty); `wEx2` copies the `RowSet` into
the `Run`, writes `Ok(b)` and returns. `exit_piece`: `Pieces.exit`, given the drop's contract
(`Glue.RowSetDropSpec`, `DropGlue.RowSetDropSpec`'s statement).

The objects at the end are the loop's (`ObjsAt`): the `Mem` and the blocks untouched
(`Dropping`), the `Run`'s words written, the `RowSet` and the steps moved (`rowSetAt_move`,
`MemWalkKit.held_move`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (walk walkEmits)
open ProverAsm.Model.End (fieldOf HeapBlock)
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes runBytes RunAt)
open ProverX64V3Clmul.KeccakGkr (Frame eraseAll InBlocks not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem.Glue (rowSetFree rowSetReads RowSetOk)

public section

/-! ## Words and bytes a walk writes -/

/-- The bytes of `x`'s low `n` bytes are the word `x mod 256 ^ n`. -/
theorem wordAt_written {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) : WordAt d a n (x.toNat % 256 ^ n) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by positivity)) fun i hi ↦ ?_
  have := h i (by simpa using hi)
  rw [this, List.getElem_map, List.getElem_range, ProverX64V3Clmul.Hints.byteOf_eq']
  have hpow : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by rw [← pow_add]; congr 1; omega
  have key : x.toNat % 256 ^ n / 256 ^ i % 256 = x.toNat / 256 ^ i % 256 := by
    rw [hpow, Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_pow_self 256 (by omega : n - i ≠ 0))]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  exact key.symm

/-- The writes `ws` (region, offset, bytes, value) are in the walk's state. -/
theorem writesWords_spec {mem : List Write} {ws : List (Nat × Nat × Nat × Sym)}
    (h : writesWords mem ws = true) {q : Nat × Nat × Nat × Sym} (hq : q ∈ ws) :
    ∀ i < q.2.2.1, findWrite q.1 (q.2.1 + i) mem = some (q.2.2.2, i) := by
  intro i hi
  have := List.all_eq_true.mp (List.all_eq_true.mp h q hq) i (List.mem_range.mpr hi)
  simpa using this

/-- **A word a walk wrote**, `n ≤ size` bytes of `v` at offset `o` of region `r`. -/
theorem Match.word_written [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {ws : List (Nat × Nat × Nat × Sym)} (hws : writesWords S.mem ws = true)
    {r o n : Nat} {v : Sym} (hq : (r, o, n, v) ∈ ws) {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) :
    WordAt m'.dmem (b + BitVec.ofNat 64 o) n ((v.eval env).toNat % 256 ^ n) :=
  wordAt_written (hm.bytesAt_write hb hle (writesWords_spec hws hq))

/-- **The bytes a walk copied** from region `0` at `o` to region `r` at `d`, as they were. -/
theorem Match.copy_at [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r d n o : Nat} (hok : copiesAt S.mem r d n o = true) {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hn : d + n ≤ sz)
    (hmap : ∀ i < n, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i))).isSome) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 (d + i)) =
      env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i)) := by
  intro i hi
  obtain ⟨o', n', t, hf, hot, ht, hn8⟩ :=
    copyByteOk_spec (List.all_eq_true.mp hok i (List.mem_range.mpr hi))
  rw [hm.mem r b sz hb (d + i) (by omega)]
  unfold memByte
  rw [hf]
  show some (Sym.byteOf (env.load 0 o' n') t) = _
  rw [byteOf_load ht hn8, hot]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  rw [hx]; rfl

/-- An address of a range, as its base plus an offset. -/
theorem inRange_shift {a p : BitVec 64} {o n : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 (o + i) := by
  refine ⟨(p - (a + BitVec.ofNat 64 o)).toNat, h, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  symm
  rw [BitVec.add_comm]
  exact BitVec.sub_add_cancel _ _

/-- A word moves with its bytes. -/
theorem wordAt_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hc : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [hc i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hc i (List.mem_range.mp hi)]

/-- A word at an offset of a place, moved with its bytes. -/
theorem wordAt_moveOff {d d' : DataMem} {a a' : BitVec 64} {o n v : Nat}
    (h : WordAt d (a + BitVec.ofNat 64 o) n v)
    (hc : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 (o + i)) = d.get? (a + BitVec.ofNat 64 (o + i))) :
    WordAt d' (a' + BitVec.ofNat 64 o) n v :=
  wordAt_move h fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc i hi

/-- A `Vec`'s header moves with its 24 bytes. -/
theorem vecHdrAt_move {d d' : DataMem} {a a' : BitVec 64} {h : VecHdr} {len : Nat}
    (H : VecHdrAt d a h len)
    (hc : ∀ i < 24, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    VecHdrAt d' a' h len := by
  obtain ⟨h0, h8, h16, hl⟩ := H
  refine ⟨wordAt_move h0 fun i hi ↦ hc i (by omega),
    wordAt_moveOff (o := 8) h8 fun i hi ↦ hc _ (by omega),
    wordAt_moveOff (o := 16) h16 fun i hi ↦ hc _ (by omega), hl⟩

/-- **A `Rows<_>` moves** with its 32 bytes, its chunks' `Vec`'s block kept. -/
theorem rowsAt_move {d d' : DataMem} {a a' : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n)
    (hc : ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (h.outer.block 24) p → d'.get? p = d.get? p) : RowsAt d' a' h n := by
  obtain ⟨ho, hn, hl, hch⟩ := H
  refine ⟨vecHdrAt_move ho fun i hi ↦ hc i (by omega),
    wordAt_moveOff (o := 24) hn fun i hi ↦ hc _ (by omega), hl, fun i hi ↦ ⟨(hch i hi).1,
      ProverX64V3Clmul.Hints.VecHdrAt.of_agree (hch i hi).2 fun p hp ↦ hb p (VecHdr.inBlock_of ?_ hp)⟩⟩
  have := ho.2.2.2
  omega

/-- **A `RowSet` moves** with its 192 bytes, its blocks kept. -/
theorem rowSetAt_move {d d' : DataMem} {a a' : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh)
    (hc : ∀ i < 192, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p) : RowSetAt d' a' rh := by
  obtain ⟨hlen, hr⟩ := H
  refine ⟨hlen, fun j hj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hr j hj
  refine ⟨n, rowsAt_move hn (fun i hi ↦ ?_) fun p hp ↦ hb p ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc _ (by omega)
  · refine inRegions_mono (fun r hr ↦ ?_) hp
    have hz : j < (rh.zip rowBytes).length := by simp [hlen, rowBytes]; omega
    have hm := List.getElem_mem hz
    rw [List.getElem_zip] at hm
    exact List.mem_flatMap.mpr ⟨_, hm, List.mem_append_left _ hr⟩

/-! ## The placeholder `RowSet` -/

/-- **The `Run`'s placeholder `RowSet`** (six empty `Rows`) owns no block: its drop frees nothing,
reads nothing in a block, and each `Rows` is within its capacity (`RowSetOk`, from `RowsAt`). -/
theorem placeholder_drop {d : DataMem} {a : BitVec 64}
    (h : RowSetAt d a (List.replicate 6 ⟨⟨0, 8⟩, []⟩)) :
    rowSetFree d a = [] ∧ rowSetReads d a = [] ∧ RowSetOk d a := by
  have hz : ∀ j < 6, fieldOf d (a + BitVec.ofNat 64 (32 * j)) 0 = 0 ∧
      fieldOf d (a + BitVec.ofNat 64 (32 * j)) 2 = 0 := by
    intro j hj
    obtain ⟨n, hn⟩ := h.2 j (by simpa using hj)
    have hv := hn.1
    simp only [List.getElem_replicate, List.length_nil] at hv
    unfold fieldOf
    refine ⟨?_, ?_⟩
    · rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      exact hv.1.2
    · exact hv.2.2.1.2
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · unfold rowSetFree Glue.fieldsFree Glue.arrayFree
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨h0, h2⟩ := hz j (List.mem_range.mp hj)
    simp [Glue.rowsFree, Glue.vecVecFree, Glue.arrayFree, Glue.vecFree, h0, h2]
  · unfold rowSetReads Glue.fieldsReads
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    obtain ⟨-, h2⟩ := hz j (List.mem_range.mp hj)
    simp [Glue.vecVecReads, h2]
  · obtain ⟨h0, h2⟩ := hz j hj
    unfold Glue.VecOk
    omega

/-! ## Frames -/

/-- **Writes after a run, apart from what the runtime came to own**, extend its frame. -/
theorem frame_extend [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {W G Y : BitVec 64 → Prop}
    {m0 m m' : MachineData} (F : Frame rt σ0 σ W G m0 m) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem Y)
    (hY : ∀ p, Y p → ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ G p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ0 σ (fun p ↦ W p ∨ Y p) G m0 m' := by
  obtain ⟨hk0, hinv, hla, hs0, ho, hgs⟩ := F
  have hno : ∀ p, Y p → ¬ σ.own p := fun p hy hown ↦ by
    obtain ⟨h1, h2, h3⟩ := hY p hy
    rcases ho p hown with h' | h' | h'
    · exact h1 h'
    · exact KeccakGkr.not_isNone_of_isSome h2 h'
    · exact h3 h'
  refine ⟨fun p hp ↦ hk p (hk0 p hp), rt.inv_frame σ _ _ hinv fun p hp ↦ hs p fun hy ↦ hno p hy hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ ?_, ho,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hs hgot⟩
  refine (hs p fun hy ↦ hp (.inr (.inl (.inr hy)))).trans (hs0 p fun h' ↦ hp ?_)
  rcases h' with h' | h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl (.inl h'))
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))

theorem ends_setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

end

/-! ## The fixed regions' environment -/

/-- A walk's write ranges `lim` lie in their regions. -/
@[expose] public def limFits (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ decide (q.2.2 ≤ (fixedSizes[q.1]?).getD 0)

/-- A walk's write ranges `lim` miss bytes `[lo, hi)` of region `j`. -/
@[expose] public def limMisses (lim : List (Nat × Nat × Nat)) (j lo hi : Nat) : Bool :=
  lim.all fun q ↦ q.1 != j || decide (q.2.2 ≤ lo) || decide (hi ≤ q.2.1)

/-- A walk's write ranges `lim` are an exit's (`Ctx.ExitW`): the frame below `R + 2632`, the
result, the `Run`. -/
@[expose] public def limExit (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 2640)) || (q.1 == 1 && decide (q.2.2 ≤ walkResBytes)) ||
    (q.1 == 3 && decide (q.2.2 ≤ runBytes))

/-- The bytes a walk writes in the ranges `lim` of the fixed regions. -/
@[expose] public def LimW [Kraken.Labels] (env : Env) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) :
    Prop :=
  ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧
    p.toNat < b.toNat + q.2.2

public section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {me : MachineData}

theorem Ctx.env_regions {m : MachineData} {ro : List Nat} {ret : BitVec 64} {j : Nat}
    {b : BitVec 64} {sz : Nat} (h : (c.env m [] ro ret).regions[j]? = some (b, sz)) :
    c.fixedRegs[j]? = some (b, sz) := by
  change (c.fixedRegs ++ [])[j]? = _ at h
  simpa using h

theorem Ctx.env_ptr {m : MachineData} {ro : List Nat} {ret : BitVec 64} {j : Nat} {r : Region}
    (hj : c.fixedRegs[j]? = some r) (n : Nat) :
    (Sym.ptr j (n : Int)).eval (c.env m [] ro ret) = r.1 + BitVec.ofNat 64 n :=
  eval_ptr (c.env_base_fixed m [] ro ret hj) n

theorem Ctx.env_base {m : MachineData} {ro : List Nat} {ret : BitVec 64} {j : Nat} {r : Region}
    (hj : c.fixedRegs[j]? = some r) : (c.env m [] ro ret).base j = r.1 :=
  Env.base_eq (c.env_base_fixed m [] ro ret hj)

/-- **The fixed regions' environment at a later machine** is well formed. -/
theorem On.env_wf' (h : On c s L me) {m : MachineData} (hk : Kept me.dmem m.dmem) {ro : List Nat}
    {ret : BitVec 64} : (c.env m [] ro ret).WFRo := by
  refine Env.wf_of_ro (allOf_forall fun e he ↦ ?_) fun r r' b b' n n' _ hne hb hb' ↦ ?_
  · change e ∈ c.fixedRegs ++ [] at he
    rw [List.append_nil] at he
    exact ⟨fun i hi ↦ hk _ (h.held.mapped e he i hi), h.fixed_noWrap he⟩
  · exact h.fixed_apart hne (Ctx.env_regions hb) (Ctx.env_regions hb')

/-- **A written byte of fixed region `j`** at offset `t` is in one of `lim`'s ranges of region
`j`. -/
theorem On.lim_off (h : On c s L me) {m : MachineData} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limFits lim = true) {j t : Nat} {r : Region}
    (hj : c.fixedRegs[j]? = some r) (ht : t < r.2)
    (hp : LimW (c.env m [] ro ret) lim (r.1 + BitVec.ofNat 64 t)) :
    ∃ q ∈ lim, q.1 = j ∧ q.2.1 ≤ t ∧ t < q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hf := Ctx.env_regions hb
  have hnwr : NoWrap r.1 r.2 := h.fixed_noWrap (List.mem_of_getElem? hj)
  have hpt : (r.1 + BitVec.ofNat 64 t).toNat = r.1.toNat + t :=
    KeccakGkr.toNat_add_of_lt (by unfold NoWrap at hnwr; omega)
  by_cases hq1 : q.1 = j
  · rw [hq1, hj, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨q, hq, hq1, by omega, by omega⟩
  · exfalso
    have hsz : q.2.2 ≤ sz := by
      have := List.all_eq_true.mp hlim q hq
      simp only [decide_eq_true_eq] at this
      have e : fixedSizes = c.fixedRegs.map (·.2) := rfl
      rw [e, List.getElem?_map, hf] at this
      simpa using this
    have hnwb : NoWrap b sz := h.fixed_noWrap (List.mem_of_getElem? hf)
    have hin : InRange b sz (r.1 + BitVec.ofNat 64 t) := by
      unfold NoWrap at hnwb
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwb]
      omega
    have hin' : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 t) := ProverX64V3Clmul.Hints.inRange_off0 ht
    exact not_inRange_of_apart (h.fixed_apart hq1 hf hj) hnwb hnwr hin hin'

/-- **A walk that writes only `lim` keeps** bytes `[lo, hi)` of fixed region `j` that `lim`
misses. -/
theorem On.lim_keeps (h : On c s L me) {m m' : MachineData} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limFits lim = true)
    (hs : SameOutside m.dmem m'.dmem (LimW (c.env m [] ro ret) lim)) {j lo hi : Nat} {r : Region}
    (hj : c.fixedRegs[j]? = some r) (hmiss : limMisses lim j lo hi = true) (hhi : hi ≤ r.2)
    {t : Nat} (h1 : lo ≤ t) (h2 : t < hi) :
    m'.dmem.get? (r.1 + BitVec.ofNat 64 t) = m.dmem.get? (r.1 + BitVec.ofNat 64 t) :=
  hs _ fun hp ↦ by
    obtain ⟨q, hq, hqj, hq1, hq2⟩ := h.lim_off hlim hj (by omega) hp
    have := List.all_eq_true.mp hmiss q hq
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
    omega

/-- **A walk that writes only an exit's ranges** writes what `Ctx.ExitW` allows. -/
theorem On.lim_exitW (h : On c s L me) {m : MachineData} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hlim : limExit lim = true) {p : BitVec 64}
    (hp : LimW (c.env m [] ro ret) lim p) : c.ExitW p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hf := Ctx.env_regions hb
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hin : ∀ {j : Nat} {r : Region}, c.fixedRegs[j]? = some r → q.1 = j → q.2.2 ≤ r.2 →
      InRange r.1 r.2 p := fun {j r} hj hqj hle ↦ by
    rw [hqj, hj, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hnw : NoWrap r.1 r.2 := h.fixed_noWrap (List.mem_of_getElem? hj)
    unfold NoWrap at hnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
    omega
  rcases hq' with (⟨h0, hle⟩ | ⟨h1', hle⟩) | ⟨h3, hle⟩
  · refine .inl ⟨hin (j := 0) c.fixedRegs_frame h0 (by show q.2.2 ≤ 2696; omega), ?_⟩
    rw [h0, c.fixedRegs_frame, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    obtain ⟨hR1, -⟩ := h.R_bounds
    have : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    omega
  · exact .inr (.inl (hin (j := 1) (r := (c.res, walkResBytes)) rfl h1' hle))
  · exact .inr (.inr (hin (j := 3) (r := (c.ra, runBytes)) rfl h3 hle))

/-- **A fixed region's byte is not on the stack of a call from `R - 8`.** -/
theorem On.fixed_not_scratch (h : On c s L me) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : InRegions c.fixedRegs p) : ¬ scratch m c.S p := by
  intro hsc
  obtain ⟨hR1, hR2⟩ := h.R_bounds
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold scratch at hsc
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]; omega),
    KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8] at hsc
  obtain ⟨r, hr, hin⟩ := hp
  rcases List.mem_cons.mp hr with rfl | hr
  · have := (h.frame_iff.mp hin).1
    omega
  · have hcs : c.CS p := h.cs_iff.mpr ⟨by omega, by omega⟩
    have hnw : NoWrap r.1 r.2 := h.fixed_noWrap (List.mem_cons_of_mem _ hr)
    have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
      unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le hR1]; omega
    exact not_inRange_of_apart' hnw hnw' (h.held.stack.1 r (List.mem_append_right _ hr)) hin hcs

/-- The stack of a call from `R - 8` is the callees' stack. -/
theorem On.scratch_cs (h : On c s L me) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratch m c.S p) : c.CS p := by
  obtain ⟨hR1, hR2⟩ := h.R_bounds
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold scratch at hp
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]; omega),
    KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8] at hp
  exact h.cs_iff.mpr ⟨by omega, by omega⟩

/-- A byte of a fixed region but the frame is not the callees' stack. -/
theorem On.tail_not_cs (h : On c s L me) {r : Region} (hr : r ∈ c.fixedRegs.tail) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ c.CS p := fun hcs ↦ by
  obtain ⟨hR1, -⟩ := h.R_bounds
  have hnw : NoWrap r.1 r.2 := h.fixed_noWrap (List.mem_of_mem_tail hr)
  have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    unfold NoWrap; rw [KeccakGkr.toNat_sub_of_le hR1]; omega
  exact not_inRange_of_apart' hnw hnw' (h.held.stack.1 r (List.mem_append_right _ hr)) hp hcs

/-- The stack and return slot of a call from `R - 8` are the callees' stack. -/
theorem On.scratchRet_cs (h : On c s L me) {m : MachineData} (hrsp : rspOf m = c.R - 8#64)
    {p : BitVec 64} (hp : scratchRet m c.S p) : c.CS p := by
  obtain ⟨hR1, hR2⟩ := h.R_bounds
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  unfold scratchRet at hp
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hp
  exact h.cs_iff.mpr ⟨by omega, by omega⟩

/-- A fixed region's bytes are data memory none of the runtime's, at no GOT slot. -/
theorem On.fixed_facts (h : On c s L me) {p : BitVec 64} (hp : InRegions c.fixedRegs p) :
    ¬ s.σ.own p ∧ (me.dmem.get? p).isSome ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨r, hr, hin⟩ := hp
  refine ⟨h.held.notOwned p ⟨r, List.mem_append_left _ hr, hin⟩, ?_, fun l hl i hi e ↦ ?_⟩
  · have := h.held.mapped r hr _ hin
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
  · subst e
    exact h.held.got r (List.mem_append_left _ hr) l hl i hi hin

end

/-! ## The write-back -/

/-- The write-back's write ranges before the drop and after it. -/
@[expose] public def lim1 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 152, 344), (3, 0, 48), (3, 240, 288)]

@[expose] public def lim2 : List (Nat × Nat × Nat) := [(1, 0, 9), (3, 48, 240)]

public section
variable [Host] {k : Nat} {c : Ctx} {a : Start} {L : Nat}

/-- **The write-back from 7396**: the run's state put back into the `Run`, its `RowSet` dropped
and replaced by the loop's, `Ok(b)`, returned in `WalkMemPost`. -/
theorem exit_main (hpl : Placed ExecuteMem.code k) (hdrop : Glue.RowSetDropSpec c.rt c.S)
    {s : LS} {b : Bool} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 7396))
    (hon : On c s L st.data) (acc : Acc c a s [] st.data) (rel : Rel c a s)
    (hw : walk c.plan c.stop s.ks s.mem s.r = .ok (b, s.mem, s.r, s.ks))
    (he : walkEmits c.plan c.prog c.stop s.ks s.mem s.r = []) (hstLt : s.r.steps < 2 ^ 64)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 s.r.steps)
    (hrdx : (reg st.data .rdx).toNat % 2 ^ 32 = s.r.pc)
    (hrax : (reg st.data .rax).toNat % 2 ^ 32 = s.r.fp) (hr14 : reg st.data .r14 = c.ra)
    (hrbx : (reg st.data .rbx).toNat % 256 = if b then 1 else 0) :
    Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ AtStop st) st := by
  obtain ⟨me, pc0⟩ := st
  simp only at hpc hon acc hrcx hrdx hrax hr14 hrbx
  subst hpc
  have hR3 : c.fixedRegs[3]? = some (c.ra, runBytes) := rfl
  have hR1 : c.fixedRegs[1]? = some (c.res, walkResBytes) := rfl
  have hR0 := c.fixedRegs_frame
  obtain ⟨hcap0, hcap24, hrs0, -, h240⟩ := hon.held.places
  -- The walk to the drop.
  have hwf1 : (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec).WFRo :=
    hon.env_wf (by simp) (by simp) (by simp)
  have hword0 : ∀ {o v : Nat} {x : BitVec 64}, WordAt me.dmem (c.ra + BitVec.ofNat 64 o) 8 v →
      x.toNat = v → ∀ i < 8, me.dmem.get? (c.ra + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf x i) :=
    fun hw hx i hi ↦ by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ProverX64V3Clmul.Hints.get?_of_wordAt hw hi,
        ProverX64V3Clmul.Hints.byteOf_eq', hx]
  have hm1 : Match (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec) ex1S me := by
    refine hon.handler_match (fun l hl ↦ by cases hl) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
      (fun w hw i hi ↦ ?_) (fun q hq ↦ by cases hq)
    · simp only [List.mem_singleton] at hq
      subst hq
      show reg me .r14 = (Sym.ptr 3 ((0 : Nat) : Int)).eval _
      rw [hr14, Ctx.env_ptr hR3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · simp only [exitW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only at hi ⊢ <;> rw [Ctx.env_base hR3]
      · exact hword0 (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap0.1)
          (by simp [Sym.eval]) i hi
      · exact hword0 hcap24.1 (by simp [Sym.eval]) i hi
      · exact hword0 h240 (by simp [Sym.eval]) i hi
  obtain ⟨hwithin1, hfw0, -, hcopy1, hwords1, hrdi1, hr14', hrbx1, hrsp1⟩ := ex1_S0
  refine walk_then hpl wEx1 hwf1 ⟨rfl, trivial⟩ rfl hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ ↦ ?_, trivial⟩
  have hk1 : Kept me.dmem st1.data.dmem := hm1'.kept_ro hwf1
  have hs1 : SameOutside me.dmem st1.data.dmem
      (LimW (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec) lim1) :=
    hm1'.sameOutside_within hwf1 hwithin1
  have hY1 : ∀ p, LimW (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec) lim1 p → c.ExitW p :=
    fun p hp ↦ hon.lim_exitW (by decide) hp
  have F1 := hon.frame_of_fixed hk1 hs1 fun p hp ↦ c.exitW_fixed (hY1 p hp)
  have hreg1 : ∀ {r : Reg64} {v : Sym}, wEx1.S0.reg r = some v →
      reg st1.data r = v.eval (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec) :=
    fun h ↦ hm1'.regs _ _ h
  have hrsp1' : rspOf st1.data = c.R - 8#64 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hreg1 hrsp1,
      show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, Ctx.env_ptr hR0,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi : reg st1.data .rdi = c.ra + 48#64 := by
    rw [hreg1 hrdi1, show (Sym.ptr 3 48 : Sym) = Sym.ptr 3 ((48 : Nat) : Int) from rfl, Ctx.env_ptr hR3]
  have hdf1 : st1.data.df = false := hm1'.df.trans hon.df
  -- The runtime's precondition for the drop.
  have hpreR : RtPre c.rt (c.S + 8) s.σ { st1.data with regs := me.regs } :=
    KeccakGkr.RtPre.of_frame hon.rt (F1.congr (m2 := { st1.data with regs := me.regs }) rfl) rfl
      le_rfl fun _ h ↦ h.elim
  have hpre : RtPre c.rt c.S s.σ st1.data :=
    ProverX64V3Clmul.Runtime.RtPre.of_push (j := 8) hpreR
      (by rw [hrsp1', show rspOf { st1.data with regs := me.regs } = c.R from hon.rsp])
      (fun _ h ↦ h) fun _ _ ↦ rfl
  -- The placeholder `RowSet`, kept by the walk.
  have hrs1 : RowSetAt st1.data.dmem (c.ra + 48#64) (List.replicate 6 ⟨⟨0, 8⟩, []⟩) :=
    rowSetAt_of_agree hrs0 fun p hp ↦ by
      rcases hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := inRange_shift (o := 48) hp
        exact hon.lim_keeps (lo := 48) (hi := 240) (by decide) hs1 hR3 (by decide)
          (show 240 ≤ runBytes by decide)
          (by omega) (by omega)
      · rw [show rowSetBlocks (List.replicate 6 (⟨⟨0, 8⟩, []⟩ : RowsHdr)) = [] by decide] at hp
        obtain ⟨_, h, -⟩ := hp
        cases h
  obtain ⟨hfree, hreads, hok⟩ := placeholder_drop hrs1
  have hnwRun : NoWrap c.ra runBytes := hon.fixed_noWrap (r := (c.ra, runBytes)) (List.mem_of_getElem? hR3)
  have hinRun : ∀ {i : Nat}, i < 184 → InRange c.ra runBytes (c.ra + 48#64 + BitVec.ofNat 64 i) :=
    fun hi ↦ ProverX64V3Clmul.Hints.inRange_off (by unfold runBytes; omega)
  have hP : RowSetOk st1.data.dmem (reg st1.data .rdi) ∧
      Glue.GluePre c.rt c.S s.σ [(reg st1.data .rdi, 184)]
        (rowSetFree st1.data.dmem (reg st1.data .rdi)) (rowSetReads st1.data.dmem (reg st1.data .rdi))
        [] st1.data := by
    rw [hrdi, hfree, hreads]
    refine ⟨hok, hpre, hdf1, fun q hq ↦ ?_, fun q hq ↦ ?_, rfl, List.nodup_nil, nofun, nofun, nofun⟩
    · simp only [List.mem_singleton] at hq
      subst hq
      have hfx := fun {i : Nat} (hi : i < 184) ↦ hon.fixed_facts ⟨(c.ra, runBytes), List.mem_of_getElem? hR3, hinRun hi⟩
      refine ⟨fun i hi ↦ hk1 _ (hfx hi).2.1, ?_, fun i hi ↦ ⟨(hfx hi).1, ?_⟩⟩
      · unfold NoWrap at hnwRun ⊢
        rw [KeccakGkr.toNat_add_of_lt (by unfold runBytes at hnwRun; omega)]
        unfold runBytes at hnwRun; omega
      · exact fun hsc ↦ hon.tail_not_cs (r := (c.ra, runBytes)) (by simp [Ctx.fixedRegs]) (hinRun hi)
          (hon.scratchRet_cs hrsp1' hsc)
    · simp only [List.mem_singleton] at hq
      subst hq
      intro l hl i hi hin
      exact hon.held.got (c.ra, runBytes) (List.mem_append_left _ (List.mem_of_getElem? hR3)) l hl i hi
        (ProverX64V3Clmul.Hints.inRange_sub (o := 48) (by unfold runBytes; omega) hin)
  -- The drop.
  refine call_leaf (env := c.env me [] [] (Host.addrOf (k + 7454)).toBitVec) hpc1 (hdrop s.σ []) hP
    fun st2 hpc2 hrsp2 ⟨σ', hpost, hlive', hdf2⟩ ↦ ?_
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp1']; exact BitVec.sub_add_cancel _ _
  have hk2 : Kept st1.data.dmem st2.data.dmem := hpost.1.2
  have hsv2 := hpost.1.1
  have hdropKeep : ∀ p, InRegions c.fixedRegs p → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p hp
    obtain ⟨hno, hmap, -⟩ := hon.fixed_facts hp
    refine hpost.2.2.2.1 p fun h' ↦ ?_
    rcases h' with h' | h' | ⟨_, hb, -⟩ | h'
    · exact hno h'
    · exact hon.fixed_not_scratch hrsp1' hp h'
    · cases hb
    · exact KeccakGkr.not_isNone_of_isSome (hk1 p hmap) h'
  have hkeep12 : ∀ {j lo hi t : Nat} {r : Region}, c.fixedRegs[j]? = some r →
      limMisses lim1 j lo hi = true → hi ≤ r.2 → lo ≤ t → t < hi →
      st2.data.dmem.get? (r.1 + BitVec.ofNat 64 t) = me.dmem.get? (r.1 + BitVec.ofNat 64 t) := by
    intro j lo hi t r hj hm hle h1 h2
    rw [hdropKeep _ ⟨r, List.mem_of_getElem? hj, ProverX64V3Clmul.Hints.inRange_off0 (by omega)⟩]
    exact hon.lim_keeps (by decide) hs1 hj hm hle h1 h2
  have hslot2 : ∀ {o n v : Nat}, WordAt me.dmem (c.slot o) n v →
      limMisses lim1 0 (o + 8) (o + 8 + n) = true → o + 8 + n ≤ frameBytes →
      WordAt st2.data.dmem (c.slot o) n v := fun hw hm hle ↦
    hw.of_agree fun i hi ↦ by
      rw [c.slot_add]
      exact hkeep12 (j := 0) hR0 hm hle (by omega) (by omega)
  -- The walk after the drop.
  set env2 := c.env st2.data [] [] 0 with henv2
  have hwf2 : env2.WFRo := hon.env_wf' fun p hp ↦ hk2 p (hk1 p hp)
  have hb0 : env2.base 0 = c.R - 8#64 := Ctx.env_base hR0
  have hm2 : Match env2 ex2S st2.data := by
    refine { match_ofMachine_ro (m := st2.data) (vars := fun _ ↦ 0) (ret := 0) (ro := [])
        (sregions := fixedSizes) (labels := []) (bounds := []) (aliases := [])
        (known := [(.rsp, .ptr 0 8), (.r14, .ptr 3 48)])
        (by show RegionsOk ((c.fixedRegs ++ []).map fun r : Region ↦ r.2) (c.fixedRegs ++ []); exact regionsOk_snd _)
        ⟨?_, ?_, trivial⟩ trivial trivial trivial with known := ?_ }
    · show rspOf st2.data = (Sym.ptr 0 ((8 : Nat) : Int)).eval env2
      rw [Ctx.env_ptr hR0, hrsp2']
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg st2.data .r14 = (Sym.ptr 3 ((48 : Nat) : Int)).eval env2
      rw [Ctx.env_ptr hR3, show reg st2.data .r14 = reg st1.data .r14 from hsv2 .r14 rfl, hreg1 hr14',
        show (Sym.ptr 3 48 : Sym) = Sym.ptr 3 ((48 : Nat) : Int) from rfl, Ctx.env_ptr hR3]
    · intro w hw i hi
      obtain rfl : w = ⟨0, 32, 8, .ptr 1 0⟩ := by simpa [ex2S] using hw
      show st2.data.dmem.get? (env2.base 0 + BitVec.ofNat 64 (24 + 8 + i)) =
        some (Sym.byteOf ((Sym.ptr 1 ((0 : Nat) : Int)).eval env2) i)
      rw [hb0]
      exact slot_byte (hslot2 (o := 24) (n := 8) (v := c.res.toNat) (hon.slot (w := (24, 8, c.res.toNat)) (by simp [slotWords])) (by decide)
        (by decide)) (by rw [Ctx.env_ptr hR1]; simp) hi
  obtain ⟨hwithin2, hcopy2, hwords2, hrbx2, hr12, hr13, hr14_2, hr15, hrbp2, hrsp3⟩ := ex2_S0
  refine walk_then hpl wEx2 hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (LimW env2 lim2) :=
    hm3.sameOutside_within hwf2 hwithin2
  have hreg3 : ∀ {r : Reg64} {v : Sym}, wEx2.S0.reg r = some v → reg st3.data r = v.eval env2 :=
    fun h ↦ hm3.regs _ _ h
  have hdf3 : st3.data.df = false := hm3.df.trans hdf2
  have hkeep23 : ∀ {j lo hi t : Nat} {r : Region}, c.fixedRegs[j]? = some r →
      limMisses lim2 j lo hi = true → hi ≤ r.2 → lo ≤ t → t < hi →
      st3.data.dmem.get? (r.1 + BitVec.ofNat 64 t) = st1.data.dmem.get? (r.1 + BitVec.ofNat 64 t) := by
    intro j lo hi t r hj hm hle h1 h2
    rw [hon.lim_keeps (by decide) hs3 hj hm hle h1 h2]
    exact hdropKeep _ ⟨r, List.mem_of_getElem? hj, ProverX64V3Clmul.Hints.inRange_off0 (by omega)⟩
  -- The callee-saved registers, popped from the saved slots.
  have hsaved : ∀ {o : Nat} {x : BitVec 64} {r : Reg64}, wEx2.S0.reg r = some (.load 0 (o + 8) 8) →
      WordAt me.dmem (c.slot o) 8 x.toNat → limMisses lim1 0 (o + 8) (o + 16) = true →
      o + 16 ≤ frameBytes → st3.data.regs.get64 r = x := by
    intro o x r hr hw hm hle
    refine (hreg3 hr).trans ?_
    show env2.load 0 (o + 8) 8 = x
    rw [load_slot (hslot2 hw hm hle), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hss := hon.slots.2.2
  have hsv : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = c.m0.regs.get64 r := by
    have h1 := hsaved (o := 2632) hrbx2 hss.1 (by decide) (by decide)
    have h2 := hsaved (o := 2640) hr12 hss.2.1 (by decide) (by decide)
    have h3 := hsaved (o := 2648) hr13 hss.2.2.1 (by decide) (by decide)
    have h4 := hsaved (o := 2656) hr14_2 hss.2.2.2.1 (by decide) (by decide)
    have h5 := hsaved (o := 2664) hr15 hss.2.2.2.2.1 (by decide) (by decide)
    have h6 := hsaved (o := 2672) hrbp2 hss.2.2.2.2.2.1 (by decide) (by decide)
    intro r hr
    cases r <;> simp [calleeSaved] at hr
    · exact h1
    all_goals first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
  -- The frame of the whole exit, as a run from `me`.
  have hY2 : ∀ p, LimW env2 lim2 p → c.ExitW p := fun p hp ↦ hon.lim_exitW (by decide) hp
  have Fa := KeccakGkr.Frame.trans F1 (KeccakGkr.Frame.of_post hpost)
  have Fb := frame_extend Fa hk3 hs3
    (fun p hp ↦ by
      obtain ⟨h1, h2, -⟩ := hon.fixed_facts (c.exitW_fixed (hY2 p hp))
      refine ⟨h1, h2, fun h ↦ ?_⟩
      rcases h with h | ⟨_, hb, -⟩
      · exact h
      · cases hb)
    (fun l hl i hi hp ↦ (hon.fixed_facts (c.exitW_fixed (hY2 _ hp))).2.2 l hl i hi rfl)
  have F3 : Frame c.rt s.σ σ' (fun p ↦ c.CS p ∨ c.ExitW p) (InBlocks []) me st3.data :=
    Fb.mono (fun p hp ↦ by
      rcases hp with (hp | hp) | hp
      · exact .inr (hY1 p hp)
      · exact .inl (hon.scratch_cs hrsp1' hp)
      · exact .inr (hY2 p hp)) (fun p hp ↦ by
      rcases hp with hp | hp
      · exact hp.elim
      · exact hp)
  have D3 : Dropping c s c.ExitW me [] σ' { st3.data with regs := me.regs } :=
    ⟨hon.rsp, hdf3, F3.congr rfl, hlive', fun _ h ↦ h⟩
  have hnil : ∀ x ∈ ([] : List Region), x ∈ s.blocks := fun x hx ↦ by cases hx
  obtain ⟨hRt, hown, hswap, hhand⟩ := ends_post hon acc D3 hnil (mf := st3.data) rfl hsv
    (fun b hb ↦ by cases hb) (bl' := s.blocks) (fun b ↦ by simp)
  -- Bytes the exit kept.
  have hblk3 : ∀ {p : BitVec 64}, InRegions s.blocks p → st3.data.dmem.get? p = me.dmem.get? p := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := hp
    exact D3.block_eq hon hnil hb (by simp) hpb
  have hla3 : ∀ p, InRange c.la 24 p → st3.data.dmem.get? p = me.dmem.get? p := fun p hp ↦
    D3.fixed_eq hon hnil (r := (c.la, 24)) (by simp [Ctx.fixedRegs]) hp fun hx ↦
      hon.not_exitW (hon.fixed_noWrap (r := (c.la, 24)) (by simp [Ctx.fixedRegs]))
        (hon.fixed_apart (i := 4) (j := 0) (by decide) rfl rfl)
        (hon.fixed_apart (i := 4) (j := 1) (by decide) rfl rfl)
        (hon.fixed_apart (i := 4) (j := 3) (by decide) rfl rfl) hp hx
  have hreads3 : ∀ p, c.K.reads p → st3.data.dmem.get? p = me.dmem.get? p := fun p hp ↦ by
    obtain ⟨hno, hmap, -, hcs⟩ := hon.held.readsOk p hp
    refine D3.get_eq hno (fun h ↦ hcs (inRange_mono (by omega) h)) (fun hx ↦ ?_) (fun ⟨_, hb, _⟩ ↦ by
      cases hb) hmap
    obtain ⟨r, hr, hin⟩ := c.exitW_fixed hx
    exact hon.held.reads p ⟨r, List.mem_append_left _ hr, hin⟩ hp
  -- The `Run`'s words the first walk wrote, at the end.
  have hrun3 : ∀ {o n : Nat} {v : Sym}, (3, o, n, v) ∈ ex1Words → (o + n ≤ 48 ∨ 240 ≤ o) →
      o + n ≤ runBytes →
      WordAt st3.data.dmem (c.ra + BitVec.ofNat 64 o) n
        ((v.eval (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec)).toNat % 256 ^ n) := by
    intro o n v hq hout hle
    refine (Match.word_written hm1' hwords1 hq (c.env_base_fixed _ _ _ _ hR3) hle).of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases hout with h | h
    · exact hkeep23 (lo := 0) (hi := 48) hR3 (by decide) (show 48 ≤ runBytes by decide) (by omega)
        (by omega)
    · exact hkeep23 (lo := 240) (hi := runBytes) hR3 (by decide) le_rfl (by omega) (by omega)
  have hv1 : ∀ {o o' n v : Nat}, o' = o + 8 → WordAt me.dmem (c.slot o) n v → n ≤ 8 →
      ((Sym.load 0 o' n).eval (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec)).toNat % 256 ^ n = v := by
    intro o o' n v ho hw hn
    subst ho
    show ((c.env me [] [] (Host.addrOf (k + 7454)).toBitVec).load 0 (o + 8) n).toNat % 256 ^ n = v
    rw [load_slot hw, BitVec.toNat_ofNat]
    have h1 := lt_of_wordAt hw
    have h2 : 256 ^ n ≤ 2 ^ 64 :=
      (Nat.pow_le_pow_right (by norm_num) hn).trans (by norm_num)
    rw [Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt h1]
  have htr : ∀ (w : Width) (x : BitVec 64), (UnOp.apply .trunc w x).toNat = x.toNat % 2 ^ w.bits := by
    intro w x
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by norm_num) (bits_le w)))
  have hT := hon.held.taken
  have w0 := hrun3 (o := 0) (n := 8) (v := .load 0 1448 8) (by decide) (.inl (by decide)) (by decide)
  have w8 := hrun3 (o := 8) (n := 8) (v := .load 0 1280 8) (by decide) (.inl (by decide)) (by decide)
  have w16 := hrun3 (o := 16) (n := 8) (v := .load 0 720 8) (by decide) (.inl (by decide)) (by decide)
  have w24 := hrun3 (o := 24) (n := 8) (v := .load 0 1440 8) (by decide) (.inl (by decide)) (by decide)
  have w32 := hrun3 (o := 32) (n := 8) (v := .load 0 1384 8) (by decide) (.inl (by decide)) (by decide)
  have w40 := hrun3 (o := 40) (n := 8) (v := .load 0 1464 8) (by decide) (.inl (by decide)) (by decide)
  have w240 := hrun3 (o := 240) (n := 8) (v := .lit (2 ^ 64 - 1)) (by decide) (.inr (by decide))
    (by decide)
  have w264 := hrun3 (o := 264) (n := 8) (v := .reg .rcx) (by decide) (.inr (by decide)) (by decide)
  have w272 := hrun3 (o := 272) (n := 4) (v := .un .trunc .W32 (.reg .rdx)) (by decide)
    (.inr (by decide)) (by decide)
  have w276 := hrun3 (o := 276) (n := 4) (v := .un .trunc .W32 (.reg .rax)) (by decide)
    (.inr (by decide)) (by decide)
  have w280 := hrun3 (o := 280) (n := 4) (v := .load 0 964 4) (by decide) (.inr (by decide))
    (by decide)
  rw [hv1 rfl (hon.slot (w := (1440, 8, s.hs.cap.toNat)) (by simp [slotWords])) le_rfl] at w0
  rw [hv1 rfl (hon.slot (w := (1272, 8, s.hs.ptr.toNat)) (by simp [slotWords])) le_rfl] at w8
  rw [hv1 rfl (hon.slot (w := (712, 8, s.r.streams.size)) (by simp [slotWords])) le_rfl] at w16
  rw [hv1 rfl (hon.slot (w := (1432, 8, s.hc.cap.toNat)) (by simp [slotWords])) le_rfl] at w24
  rw [hv1 rfl (hon.slot (w := (1376, 8, s.hc.ptr.toNat)) (by simp [slotWords])) le_rfl] at w32
  rw [hv1 rfl (hon.slot (w := (1456, 8, s.pcs)) (by simp [slotWords])) le_rfl] at w40
  rw [hv1 rfl hon.held.nextFree (by decide)] at w280
  have e240 : ((Sym.lit (2 ^ 64 - 1)).eval (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec)).toNat %
      256 ^ 8 = 2 ^ 64 - 1 := rfl
  rw [e240] at w240
  have e264 : ((Sym.reg .rcx).eval (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec)).toNat %
      256 ^ 8 = s.r.steps := by
    show (reg me .rcx).toNat % 2 ^ 64 = _
    rw [hrcx, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt hstLt]
  rw [e264] at w264
  have e272 : ((Sym.un .trunc .W32 (.reg .rdx)).eval
      (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec)).toNat % 256 ^ 4 = s.r.pc := by
    show (UnOp.apply .trunc .W32 (reg me .rdx)).toNat % 2 ^ 32 = _
    rw [htr, Nat.mod_mod]; exact hrdx
  rw [e272] at w272
  have e276 : ((Sym.un .trunc .W32 (.reg .rax)).eval
      (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec)).toNat % 256 ^ 4 = s.r.fp := by
    show (UnOp.apply .trunc .W32 (reg me .rax)).toNat % 2 ^ 32 = _
    rw [htr, Nat.mod_mod]; exact hrax
  rw [e276] at w276
  have e0 : c.ra + BitVec.ofNat 64 0 = c.ra := BitVec.add_zero _
  rw [e0] at w0
  have hc24 : ∀ o : Nat, c.ra + 24#64 + BitVec.ofNat 64 o = c.ra + BitVec.ofNat 64 (24 + o) := fun o ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- The `Run`.
  have hrunAt : RunAt st3.data.dmem c.ra s.hs s.ent s.hc s.pcs s.r := by
    obtain ⟨hsz, hst, hpc', -, hcnt⟩ := hT
    refine ⟨w272, w276, w280, w264, ⟨w0, w8, w16, hsz⟩, fun i hi ↦ ?_, ⟨w24, ?_, ?_, hpc'⟩,
      fun i hi ↦ ?_⟩
    · exact streamAt_of_agree (hst i hi).1 fun p hp ↦ hblk3 (inRegions_mono
        (fun b hb ↦ by simp [LS.blocks, hb]) (VecHdr.inBlock_of (by omega) hp))
    · rw [hc24 8]; exact w32
    · rw [hc24 16]; exact w40
    · exact (hcnt i hi).of_agree fun j hj ↦ hblk3 (inRegions_mono
        (fun b hb ↦ by simp [LS.blocks, hb]) (VecHdr.inBlock (by omega) hj))
  -- The `RowSet`, moved from the loop's frame into the `Run`.
  have hfmap : ∀ {t : Nat}, t < frameBytes → (me.dmem.get? (c.R - 8#64 + BitVec.ofNat 64 t)).isSome :=
    fun ht ↦ hon.held.mapped c.frameReg (by simp [Ctx.fixedRegs]) _ ht
  have hb0' : (c.env me [] [] (Host.addrOf (k + 7454)).toBitVec).base 0 = c.R - 8#64 :=
    Ctx.env_base hR0
  have hrowsMove : ∀ i < 192, st3.data.dmem.get? (c.ra + 48#64 + BitVec.ofNat 64 i) =
      me.dmem.get? (c.rows + BitVec.ofNat 64 i) := by
    intro i hi
    have h3 := Match.copy_at hm3 hcopy2 (c.env_base_fixed _ _ _ _ hR3) (show 48 + 192 ≤ runBytes by decide)
      (fun j hj ↦ by
        rw [hb0]; exact hk2 _ (hk1 _ (hfmap (by show 152 + j < 2696; omega)))) i hi
    have h1 := Match.copy_at hm1' hcopy1 (c.env_base_fixed _ _ _ _ hR0)
      (show 152 + 192 ≤ frameBytes by decide)
      (fun j hj ↦ by rw [hb0']; exact hfmap (by show 1496 + j < 2696; omega)) i hi
    have e1 : c.ra + 48#64 + BitVec.ofNat 64 i = c.ra + BitVec.ofNat 64 (48 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e2 : c.R - 8#64 + BitVec.ofNat 64 (1496 + i) = c.rows + BitVec.ofNat 64 i := by
      rw [show 1496 + i = 1488 + 8 + i by omega]; exact (c.slot_add 1488 i).symm
    rw [e1, ← e2]
    refine h3.trans ?_
    rw [hb0]
    refine (hdropKeep _ ⟨c.frameReg, by simp [Ctx.fixedRegs],
      ProverX64V3Clmul.Hints.inRange_off0 (by show 152 + i < 2696; omega)⟩).trans (h1.trans ?_)
    rw [hb0']
    rfl
  have hrowsSub : ∀ b ∈ rowSetBlocks s.rh ++ s.hk.block lanesBytes, b ∈ s.blocks := fun b hb ↦ by
    simp only [LS.blocks, List.mem_append] at hb ⊢
    tauto
  have hrs3 : RowSetAt st3.data.dmem (c.ra + 48#64) s.rh :=
    rowSetAt_move hon.held.rows hrowsMove fun p hp ↦
      hblk3 (inRegions_mono (fun b hb ↦ hrowsSub b (List.mem_append_left _ hb)) hp)
  have hheld3 := c.K.held_move _ _ _ _ _ _ _ _ hon.held.held hrowsMove fun p hp ↦ by
    rcases hp with hp | hp
    · exact hla3 p hp
    · exact hblk3 (inRegions_mono hrowsSub hp)
  have hlanes3 : VecHdrAt st3.data.dmem c.la s.hk s.ks.size :=
    ProverX64V3Clmul.Hints.VecHdrAt.of_agree hon.held.lanes hla3
  have hent3 : ∀ i (hi : i < s.r.streams.size), c.K.Entries st3.data.dmem (s.ent i) s.r.streams[i] :=
    fun i hi ↦ c.K.entries_frame _ _ _ _ (hT.2.1 i hi).2 hreads3
  -- The result.
  have wr0 := Match.word_written hm3 hwords2 (o := 0) (n := 8) (v := .lit (2 ^ 64 - 1)) (by decide)
    (c.env_base_fixed _ _ _ _ hR1) (by decide)
  have wr8 := Match.word_written hm3 hwords2 (o := 8) (n := 1) (v := .un .trunc .W8 (.reg .rbx)) (by decide)
    (c.env_base_fixed _ _ _ _ hR1) (by decide)
  have er0 : ((Sym.lit (2 ^ 64 - 1)).eval env2).toNat % 256 ^ 8 = 2 ^ 64 - 1 := rfl
  rw [er0, BitVec.add_zero] at wr0
  have er8 : ((Sym.un .trunc .W8 (.reg .rbx)).eval env2).toNat % 256 ^ 1 = if b then 1 else 0 := by
    show (UnOp.apply .trunc .W8 (reg st2.data .rbx)).toNat % 2 ^ 8 = _
    rw [htr, Nat.mod_mod, show reg st2.data .rbx = reg st1.data .rbx from hsv2 .rbx rfl, hreg1 hrbx1]
    exact hrbx
  rw [er8] at wr8
  -- The return.
  have hRR : c.R - 8#64 + BitVec.ofNat 64 2696 = rspOf c.m0 + 8#64 := by
    unfold Ctx.R
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  refine .done _ (.inl ⟨?_, ?_, σ', s.blocks, [], tableNew a.tb0 s.tb, s.tb, hRt, hdf3, hown, hswap,
    hhand, ?_⟩)
  · rw [hpc3]
    show Int64.ofBitVec (env2.load 0 (2680 + 8) 8) = _
    rw [load_slot (hslot2 hss.2.2.2.2.2.2 (by decide) (by decide)), BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
  · show reg st3.data .rsp = _
    rw [hreg3 hrsp3, show (Sym.ptr 0 2696 : Sym) = Sym.ptr 0 ((2696 : Nat) : Int) from rfl,
      Ctx.env_ptr hR0]
    exact hRR
  · rw [← rel.1, hw]
    refine ⟨rfl, ⟨⟨s.hm, s.hs, s.ent, s.hc, s.pcs, s.rh, s.hk,
      D3.memFull hon hnil (fun x hx ↦ by cases hx), hrunAt, hent3, w240, hrs3, hlanes3, ?_, rfl⟩⟩,
      wr0, wr8⟩
    rw [rel.2, he, List.append_nil]
    exact hheld3

/-- **`Pieces.exit`**: from `ExitSt`, the return in `WalkMemPost`, given `drop_glue::<RowSet>`'s
contract. -/
theorem exit_piece {K : MemWalkKit} {rt : Runtime} {S : Nat} (hpl : Placed ExecuteMem.code k)
    (hdrop : Glue.RowSetDropSpec rt S) :
    ∀ (c : Ctx) a L st, c.K = K → c.rt = rt → c.S = S → ExitSt k c a L st →
      Eventually (step1 Host.exe) (fun st ↦ Ret c a st ∨ AtStop st) st := by
  intro c a L st _ hrt hS h
  subst hrt hS
  obtain ⟨s, b, hon, acc, rel, hw, he, hpcLt, hfpLt, hstLt, hrcx, br⟩ := h
  rcases br with ⟨hpc, hrdx, hrax, hr14, hrbx⟩ | ⟨hpc, rfl, q, n, hstop⟩
  · refine exit_main hpl hdrop hpc hon acc rel hw he hstLt hrcx ?_ ?_ hr14 ?_
    · rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s.r.pc < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt hpcLt]
    · have := congrArg BitVec.toNat hrax
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfpLt] at this
      exact this
    · have := congrArg BitVec.toNat hrbx
      rw [BitVec.toNat_setWidth] at this
      rw [show (256 : Nat) = 2 ^ 8 from rfl, this]
      cases b <;> rfl
  · -- the stop's exit joins the halt's write-back
    have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (by simp) (by simp) (by simp)
    have hm : Match (c.env st.data [] [] 0) (handlerS [] [] [] []) st.data :=
      hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hmem, hrsp, hrbx, hrdx, hrax, hr14, hrcx'⟩ := exStop_S0
    refine walk_then hpl wExStop hwf ⟨trivial, trivial⟩ hpc hm
      ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hrsp' : rspOf st'.data = rspOf st.data :=
      (hm'.regs .rsp _ hrsp).trans (hm.regs .rsp _ rfl).symm
    have hdf : st'.data.df = st.data.df := hm'.df.trans hm.df.symm
    have hreg : ∀ {r : Reg64} {v : Sym}, wExStop.S0.reg r = some v →
        reg st'.data r = v.eval (c.env st.data [] [] 0) := fun h ↦ hm'.regs _ _ h
    obtain ⟨-, spc, sst, pops, hspc, -, -, -, -, hat⟩ := hon.slots.2.1
    have hspc' : spc = s.r.pc := (hat _ _ _ hstop).1
    refine exit_main hpl hdrop hpc' (hon.congr hd hrsp' hdf) (acc.congr hd) rel hw he hstLt
      ((hreg hrcx').trans hrcx) ?_ ?_ ?_ ?_
    · rw [hreg hrdx]
      show ((c.env st.data [] [] 0).load 0 (1356 + 8) 4).toNat % 2 ^ 32 = _
      rw [load_slot hspc, BitVec.toNat_ofNat, ← hspc']
      have := lt_of_wordAt hspc
      rw [Nat.mod_eq_of_lt (show spc < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show spc < 2 ^ 32 by omega)]
    · rw [hreg hrax]
      show ((c.env st.data [] [] 0).load 0 (92 + 8) 4).toNat % 2 ^ 32 = _
      rw [load_slot hon.held.fp, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show s.r.fp < 2 ^ 64 by omega), Nat.mod_eq_of_lt hfpLt]
    · rw [hreg hr14, show (Sym.ptr 3 0 : Sym) = Sym.ptr 3 ((0 : Nat) : Int) from rfl,
        Ctx.env_ptr (r := (c.ra, runBytes)) rfl]
      exact BitVec.add_zero _
    · rw [hreg hrbx]
      show (BinOp.apply .merge .W8 (reg st.data .rbx) (BitVec.ofNat 64 1)).toNat % 256 = 1
      have := congrArg BitVec.toNat (ends_setWidth_replaceLow (reg st.data .rbx) (low .W8 (BitVec.ofNat 64 1)))
      rw [BitVec.toNat_setWidth] at this
      exact this

end

end ProverX64V3Clmul.Execute.WalkMem
