module

public import ProverAsm.Bus.X64.Table.Cuts
public import ProverAsm.Bus.X64.Table.Defs
public import ProverAsm.Bus.X64.Products.Facts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.X64.GotSlots
public meta import Bridge.ProverAsm.Statement.Bus.Layout
public meta import ProverAsm.Bus.X64.Table.Cuts

/-!
# `table_sumcheck::prove`: what its cuts carry

- the outer memory (`Out`, for `At2`): the runtime's memory at the entry and the stack below the
  frame (`Products.Out`, the same frame); the frame's heap part (`Hp`) what `TablePost` lets the body
  change: `DispatchMem` and the arguments' regions;
- the local area's base (`LocOk`): 64-aligned, its 3840 bytes at most 63 bytes below the frame's 48;
- `TablePre`'s parts by name (`pre_*`), the six `TableInput`s' region (`inputsR`), the GOT slots
  (`got_facts`), the constants' regions (`consts_ok`, `constW_ok`, `constAl_ok`);
- `Base`: what every cut from `f` on carries.

The stack's lemmas are `Products`' (`Products.rsp_sub_toNat`, `scratchRet_iff`, `below_iff`,
`stack_mapped`), which hold of any frame of 48 bytes.
-/

namespace ProverAsm.Bus.X64.Table

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Products (rsp_sub_toNat scratchRet_iff below_iff stack_mapped UsizeAt.mapped
  Mapped.append VecAt.mapped apart_of_bytes inRange_add_self and_mask_lt)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The regions `TablePre` keeps apart: the arguments', `IN_TASK`'s byte and the `tls_index`. -/
def preRs [Kraken.Labels] (sc : Scratches) (a : TableArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  a.regions m ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The function's outer memory: the runtime's at the entry and the stack below the frame of 48 bytes. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (x : BitVec 64) : Prop :=
  σ0.own x ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) x

/-- The frame's heap part: what `TablePost` lets the body change besides the stack, the frame's writes
`DispatchMem` (the runtime's memory, the unmapped, the pool's, the workers' scratches) and the arguments'
regions. -/
def Hp [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : TableArgs)
    (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ p => DispatchMem S σ0 pool wp T sc m0 p ∨ InRegions (a.regions m0) p

/-- The local area's base: 64-aligned, its 3840 bytes below the frame's 48, at most 63 bytes lower. -/
def LocOk (m0 : MachineData) (l : BitVec 64) : Prop :=
  l.toNat % 64 = 0 ∧ l.toNat + 3888 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ l.toNat + 3951

/-- The six `TableInput`s' region: 576 bytes at RSI. -/
abbrev inputsR (m0 : MachineData) : BitVec 64 × Nat := (reg m0 .rsi, 6 * tableInputBytes)

/-! ## Mapped words -/

/-- Bytes are data memory. -/
theorem bytes_mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

/-- A `TableInput`'s 96 bytes are data memory: `coeffs`, `prods`, `constant`, `cols`, `tau`. -/
theorem TableInputAt.mapped {d : DataMem} {p : BitVec 64} {b : TableInputBufs} {t : TableInputData}
    (h : TableInputAt d p b t) : Mapped d p 96 := by
  obtain ⟨⟨h0, -⟩, ⟨h1, -⟩, h2, ⟨h3, h4, -⟩, h5⟩ := h
  have hlen : t.constant.toBytes.length = 24 := by
    simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have h2' : Mapped d (off p 48) 24 := by
    have := bytes_mapped h2
    rwa [hlen] at this
  exact Mapped.append (Mapped.append (Mapped.append (Mapped.append (Mapped.append (VecAt.mapped h0)
    (VecAt.mapped h1)) (n' := 24) h2') (n' := 8) (UsizeAt.mapped h3))
    (n' := 8) (UsizeAt.mapped h4)) (n' := 8) (UsizeAt.mapped h5)

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : TableArgs} {m0 : MachineData}

theorem pre_df (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : m0.df = false := hpre.1

theorem pre_rt (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : RtPre rt S σ0 m0 := hpre.2.2.1

theorem pre_stack (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : StackOk m0 S := (pre_rt hpre).1

theorem pre_pool (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : PoolReady σ0 T pool wp cell sc m0.dmem :=
  hpre.2.2.2.1

theorem pre_inputs (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    ∀ i < 6, TableInputAt m0.dmem (off (reg m0 .rsi) (tableInputBytes * i)) (a.bufs.getD i default)
      (a.ts.getD i default) :=
  hpre.2.2.2.2.2.2.2.1

theorem pre_rodata (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : RodataPre S tableRodata (a.regions m0) m0 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_panicFree (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    PanicFree S (a.regions m0 ++ sc.regions T) m0 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_rodataSafe (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    RodataSafe σ0 pool wp T m0.dmem (tableRegions tableRodata ++ busShared ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel]) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_regions (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : Regions σ0 m0 S (preRs sc a m0) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_shared (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    SharedApart σ0 S pool wp T cell sc (preRs sc a m0 ++ tableRegions tableRodata) m0 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem pre_topoNW (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    NoWrap (addrOf topologyLabel) ProverAsm.Runtime.topoBytes :=
  (pre_shared hpre).2.1

theorem pre_poolNW (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    NoWrap (addrOf poolLabel) ProverAsm.Runtime.poolStaticBytes :=
  (pre_shared hpre).2.2.1

omit [Host] in
theorem gots_sublist : gots.Sublist runtimeSyms := by decide +kernel

theorem inputsR_mem : inputsR m0 ∈ preRs sc a m0 := by
  simp [preRs, TableArgs.regions, TableArgs.written]

/-- The `TableInput`s: off the stack, none of the runtime's, apart from its GOT slots. -/
theorem inputs_region (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    OffStack m0 S (reg m0 .rsi) 576 ∧ (∀ i < 576, ¬σ0.own (off (reg m0 .rsi) i)) ∧
      GotApart (reg m0 .rsi) 576 :=
  (pre_regions hpre).1 (inputsR m0) inputsR_mem

/-- The `TableInput`s' 576 bytes are data memory. -/
theorem inputs_mapped (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : Mapped m0.dmem (reg m0 .rsi) 576 := by
  have h := pre_inputs hpre
  have hm : ∀ i < 6, Mapped m0.dmem (off (reg m0 .rsi) (96 * i)) 96 := fun i hi => TableInputAt.mapped (h i hi)
  have h0 := hm 0 (by decide)
  rw [Nat.mul_zero, off, BitVec.add_zero] at h0
  exact Mapped.append (Mapped.append (Mapped.append (Mapped.append (Mapped.append h0 (hm 1 (by decide)))
    (hm 2 (by decide))) (hm 3 (by decide))) (hm 4 (by decide))) (hm 5 (by decide))

/-- The GOT slots: their words, apart from the stack and the `TableInput`s, none of the runtime's. -/
theorem got_facts (hpre : TablePre rt S σ0 T pool wp cell sc a m0) :
    GotAt m0 S [inputsR m0] gots ∧ ∀ l ∈ gots, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hos, hown, hga⟩ := inputs_region hpre
  have := gotAt_of_regions (pre_rt hpre) (rs := [inputsR m0])
    ⟨by simp only [List.mem_singleton, forall_eq]; exact ⟨hos, hown, hga⟩, by simp⟩ gots_sublist
  simpa using this

/-- **A frame byte**: data memory at the entry, not outer memory. -/
theorem frame_ok (hpre : TablePre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {x : BitVec 64}
    (h1 : (rspOf m0).toNat - 48 ≤ x.toNat) (h2 : x.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? x).isSome ∧ ¬Out σ0 S m0 x := by
  have hs := pre_stack hpre
  have := hs.1
  have hx : scratchRet m0 S x := (scratchRet_iff hs).mpr ⟨by omega, h2⟩
  have hm : (m0.dmem.get? x).isSome := by
    simpa using stack_mapped hs (b := x) (n := 1) (by omega) (by omega) 0 (by omega)
  refine ⟨hm, fun h => h.elim ((pre_rt hpre).2.2.2.1 x hx) fun h => ?_⟩
  rw [below_iff hs hS] at h
  omega

/-- **A GOT byte** is not outer memory. -/
theorem got_not_out (hpre : TablePre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {l : Label}
    (hl : l ∈ gots) {i : Nat} (hi : i < 8) : ¬Out σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨hg, hown⟩ := got_facts hpre
  obtain ⟨-, hnw, hap, -⟩ := hg.1 l hl
  refine fun h => h.elim (hown l hl i hi) fun h => ?_
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-- **A `TableInput`s byte** is not outer memory. -/
theorem inputs_not_out (hpre : TablePre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {i : Nat}
    (hi : i < 576) : ¬Out σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := inputs_region hpre
  refine fun h => h.elim (hown i hi) fun h => ?_
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-! ## The constants -/

/-- **A constant's region at the entry** (`consts`): not wrapping, data memory, apart from the stack
and the return address and from the `TableInput`s, none of the runtime's, aligned as `tableAlign` says. -/
structure ConstOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (c : Label × Nat) : Prop where
  nw : NoWrap (addrOf c.1) c.2
  mapped : Mapped m0.dmem (addrOf c.1) c.2
  stack : Apart (addrOf c.1) c.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  inputs : Apart (addrOf c.1) c.2 (reg m0 .rsi) 576
  own : ∀ i < c.2, ¬σ0.own (addrOf c.1 + BitVec.ofNat 64 i)
  align : (addrOf c.1).toNat % tableAlign c.1 = 0

omit [Host] in
theorem consts_pos : ∀ c ∈ consts, 0 < c.2 := by decide +kernel

omit [Host] in
theorem consts_length : consts.length = 11 := by decide +kernel

omit [Host] in
theorem ownConsts_sub : ∀ t ∈ ownConsts, t ∈ tableRodata := fun _ ht =>
  List.mem_append_left _ (List.mem_of_mem_take ht)

/-- A static the dispatches read (`DispatchReads`' bytes, `n` of them from `a`, not wrapping, data
memory): a constant's region, from `SharedApart`. -/
theorem static_ok (hpre : TablePre rt S σ0 T pool wp cell sc a m0) {l : Label} {n : Nat}
    (hnw : NoWrap (addrOf l) n) (hn : 0 < n) (hm : Mapped m0.dmem (addrOf l) n)
    (hd : ∀ i < n, DispatchReads pool wp T cell m0.dmem (addrOf l + BitVec.ofNat 64 i))
    (hal : tableAlign l = 1) : ConstOk σ0 S m0 (l, n) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have hsa := (pre_shared hpre).2.2.2
  obtain ⟨⟨hlnw, -⟩, -, -⟩ := inputs_region hpre
  unfold NoWrap at hnw hlnw
  refine ⟨hnw, hm, ?_, ?_, fun i hi => (hsa _ (hd i hi)).2.1,
    by rw [show tableAlign (l, n).1 = 1 from hal]; exact Nat.mod_one _⟩
  · have := apart_of_bytes (lo := (rspOf m0).toNat - S) (hi := (rspOf m0).toNat + 8) hnw hn (by omega)
      fun i hi h => (hsa _ (hd i hi)).1 ((scratchRet_iff hs).mpr h)
    unfold Apart
    rw [rsp_sub_toNat hs le_rfl]
    dsimp only
    omega
  · have hlr : inputsR m0 ∈ sc.regions T ++ (preRs sc a m0 ++ tableRegions tableRodata) :=
      List.mem_append_right _ (List.mem_append_left _ inputsR_mem)
    have := apart_of_bytes (lo := (reg m0 .rsi).toNat) (hi := (reg m0 .rsi).toNat + 576) hnw hn (by omega)
      fun i hi h => (hsa _ (hd i hi)).2.2.2 ⟨_, hlr, (inRange_iff (by omega)).mpr ⟨h.1, h.2⟩⟩
    unfold Apart addrOf at *
    dsimp only at *
    omega

/-- **The constants' regions at the entry.** -/
theorem consts_ok (hpre : TablePre rt S σ0 T pool wp cell sc a m0) : ∀ c ∈ consts, ConstOk σ0 S m0 c := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨hT, hRA⟩ := pre_rodata hpre
  have hRS := pre_rodataSafe hpre
  have hPF := pre_panicFree hpre
  have hNT := pre_topoNW hpre
  have hNP := pre_poolNW hpre
  obtain ⟨⟨perf, eff, ht0, ht8, ht16, -⟩, hpool, -, -⟩ := (pre_pool hpre).1
  obtain ⟨⟨hlnw, -⟩, -, -⟩ := inputs_region hpre
  unfold NoWrap at hlnw
  have hlr : inputsR m0 ∈ a.regions m0 := by simp [TableArgs.regions, TableArgs.written]
  intro c hc
  simp only [consts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨t, ht, rfl⟩ | rfl | rfl | rfl
  · have ht' := ownConsts_sub t ht
    have hpos : 0 < t.2.length := consts_pos _ (by
      simp only [consts, List.mem_append, List.mem_map]; exact .inl ⟨t, ht, rfl⟩)
    obtain ⟨⟨-, hal⟩, hm, hnw, hst⟩ := hT t ht'
    unfold NoWrap at hnw
    have htr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions tableRodata :=
      List.mem_map_of_mem ht'
    refine ⟨hnw, hm, hst, ?_,
      fun i hi => ((hRS _ (List.mem_append_left _ (List.mem_append_left _ htr))).2 i hi).1, hal⟩
    have := apart_of_bytes (lo := (reg m0 .rsi).toNat) (hi := (reg m0 .rsi).toNat + 576) hnw hpos (by omega)
      fun i hi h => hRA _ ⟨_, htr, inRange_add_self hi⟩
        ⟨_, hlr, (inRange_iff (by omega)).mpr ⟨h.1, h.2⟩⟩
    unfold Apart addrOf at *
    dsimp only at *
    omega
  · exact static_ok (n := 20) hpre hNT (by decide) (Mapped.append (Mapped.append ht0.1 ht8.1) ht16.1)
      (fun i hi => .inr (.inl (inRange_add_self hi))) (by decide +kernel)
  · exact static_ok (n := 12) hpre hNP (by decide) (Mapped.append hpool.pool.1.1 hpool.pool.2.1.1)
      (fun i hi => .inr (.inr (.inl (inRange_add_self (by unfold ProverAsm.Runtime.poolStaticBytes; omega)))))
      (by decide +kernel)
  · obtain ⟨⟨hnw, hst⟩, hra⟩ := hPF
    have hpc : TranscriptTier.panicCountAddr = addrOf globalPanicCountLabel := rfl
    rw [hpc] at hnw hst hra
    unfold NoWrap at hnw
    refine ⟨hnw, (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpool.pool).1, hst, ?_,
      fun i hi => ((hRS _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))).2 i hi).1,
      by rw [show tableAlign globalPanicCountLabel = 1 by decide +kernel]; exact Nat.mod_one _⟩
    have := apart_of_bytes (lo := (reg m0 .rsi).toNat) (hi := (reg m0 .rsi).toNat + 576) hnw (by decide) (by omega)
      fun i hi h => hra _ ⟨_, List.mem_singleton_self _, inRange_add_self hi⟩
        ⟨_, List.mem_append_left _ hlr, (inRange_iff (by omega)).mpr ⟨h.1, h.2⟩⟩
    unfold Apart addrOf at *
    dsimp only at *
    omega

/-- **A constant's byte** is not outer memory. -/
theorem const_not_out (hpre : TablePre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {c : Label × Nat}
    (hc : c ∈ consts) {i : Nat} (hi : i < c.2) : ¬Out σ0 S m0 (addrOf c.1 + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨hnw, -, hst, -, hown, -⟩ := consts_ok hpre c hc
  refine fun h => h.elim (hown i hi) fun h => ?_
  unfold Apart at hst
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hst
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-- **The constants' alignment facts**, their bases from region `r0` their labels. -/
theorem constAl_ok {env : Env} {r0 : Nat}
    (hb : ∀ j (h : j < consts.length), env.base (r0 + j) = addrOf consts[j].1)
    (hal : ∀ c ∈ consts, (addrOf c.1).toNat % tableAlign c.1 = 0) :
    ∀ q ∈ constAl r0, (q.1.eval env).toNat < q.2 := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hq
  obtain ⟨n, hn, he⟩ := Products.tableAlign_pow consts[j].1
  show (BinOp.apply .and .W64 (env.base (r0 + j) + BitVec.ofInt 64 0)
    (BitVec.ofNat 64 (tableAlign consts[j].1 - 1))).toNat < 1
  rw [hb j hj, he]
  exact and_mask_lt (by omega) (he ▸ hal _ (List.getElem_mem hj))

omit [Host] in
/-- The eight constants' words hold their bytes: byte `i` of a constant is byte `i % 8` of its word at
`8 · (i / 8)`. -/
theorem constW_bytes : ∀ t ∈ ownConsts, ∀ i < t.2.length,
    NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (wordAt8 t.2 (8 * (i / 8)))) (i % 8) = t.2.getD i 0 := by
  decide +kernel

omit [Host] in
theorem consts_take (j : Nat) (h1 : j < consts.length) (h2 : j < ownConsts.length) :
    consts[j].1 = ownConsts[j].1 := by
  have : j < 8 := by have := h2; simp [ownConsts] at this; omega
  interval_cases j <;> rfl

/-- **The constants' words**, their bases from region `r0` their labels and their bytes in place
(`TablesAt`). -/
theorem constW_ok {env : Env} {r0 : Nat}
    (hb : ∀ j (h : j < consts.length), env.base (r0 + j) = addrOf consts[j].1)
    (hby : ∀ t ∈ tableRodata, BytesAt env.mem0 (addrOf t.1) t.2) :
    ∀ w ∈ constW r0, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval env) i) := by
  intro w hw b hbn
  simp only [constW, List.mem_flatten, List.mem_mapIdx] at hw
  obtain ⟨_, ⟨j, hj, rfl⟩, hw⟩ := hw
  have ht := List.getElem_mem hj
  have hj8 : j < consts.length := by
    have := hj; rw [consts_length]; simp [ownConsts] at this; omega
  have key : ∀ o, o % 8 = 0 → o + b < ownConsts[j].2.length → b < 8 →
      env.mem0.get? (env.base (r0 + j) + BitVec.ofNat 64 (o + b)) =
        some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (wordAt8 ownConsts[j].2 o)) b) := by
    intro o ho hlt hb8
    have h1 := constW_bytes _ ht (o + b) hlt
    rw [show (o + b) / 8 = o / 8 by omega, show 8 * (o / 8) = o by omega, show (o + b) % 8 = b by omega] at h1
    rw [hb j hj8, consts_take j hj8 hj, h1, hby _ (ownConsts_sub _ ht) _ hlt]
    rw [List.getD_eq_getElem?_getD]
    generalize ownConsts[j].2 = xs at hlt ⊢
    rw [List.getElem?_eq_getElem hlt]
    rfl
  simp only [bytesW, List.mem_append, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨i, hi, rfl⟩ | hw
  · exact key (8 * i) (by omega) (by have : b < 8 := hbn; omega) hbn
  · split at hw
    · simp at hw
    · rename_i hnz
      simp only [List.mem_singleton] at hw
      subst hw
      have hb' : b < ownConsts[j].2.length % 8 := hbn
      show env.mem0.get? (env.base (r0 + j) + BitVec.ofNat 64 (8 * (ownConsts[j].2.length / 8) + b)) =
        some (NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (wordAt8 ownConsts[j].2 (8 * (ownConsts[j].2.length / 8)))) b)
      exact key _ (by omega) (by omega) (by omega)

/-- A range of the stack below the frame: data memory, apart from the frame, the `TableInput`s and the
GOT slots, outer memory. -/
theorem stack_fresh (hpre : TablePre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (reg m0 .rsi) 576 ∧
      (∀ l ∈ gots, Apart b n (gotAddr l) 8) ∧ ∀ i < n, Out σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  obtain ⟨⟨-, hlap⟩, -, -⟩ := inputs_region hpre
  unfold Apart at hlap
  rw [rsp_sub_toNat hs le_rfl] at hlap
  refine ⟨fun i hi => hk _ (stack_mapped hs (by omega) (by omega) i hi), by unfold NoWrap; omega,
    by unfold Apart; rw [h48]; omega, by unfold Apart; omega, fun l hl => ?_, fun i hi => .inr ?_⟩
  · obtain ⟨-, hnw, hap, -⟩ := (got_facts hpre).1.1 l hl
    unfold Apart at hap ⊢
    rw [rsp_sub_toNat hs le_rfl] at hap
    omega
  · rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)]; omega

end

/-! ## The cuts' common facts -/

/-- What every cut from `f` on carries: the direction flag clear, the local area at ghost 25 and the
return slot 8 below it. -/
structure Base (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  loc : LocOk m0 (g 25)
  ret : g 26 = g 25 - BitVec.ofNat 64 8

end

end ProverAsm.Bus.X64.Table
