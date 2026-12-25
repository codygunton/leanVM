module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Regions

/-!
# `next` (x86-64): the entry's facts as the kit's

`NextPre` gives the call's regions apart (`NextPre.apart`, a `Disjoint` list); `Aparts` unfolds it
into each pair of the lists' parts. From it:

- `NC.kit`: the kit's entry (`Kit.Entry`): the runtime's precondition, the state's blocks live and
  off the stack;
- `obj_clean`, `pool_clean`, `rd_clean`: the caller's objects, the pool and what the function reads
  are clean (`Kit.Clean`);
- `base_clean`: every cut's seven base regions are clean, none empty.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.End (ReadsIn)

@[expose] public section

variable [Kraken.Labels]

namespace NC

variable (c : NC)

/-- The objects `next` writes for its caller. -/
abbrev objs : List Region := nextObjs c.it c.a

/-- The names' block. -/
abbrev hb : List Region := c.h.hn.block 24

/-- What the table reads besides its header. -/
abbrev tr : List Region := HashTable.regions 24 c.h.ctrl c.h.t.mask

/-- The call's stack. -/
abbrev stk : Region := stackRegion c.m0 (c.S + nextFrame)

end NC

/-- The constants' regions. -/
abbrev poolsR : List Region := HashTable.poolRegions nextPools

/-- Two regions apart. -/
abbrev Ap (a b : Region) : Prop := Apart a.1 a.2 b.1 b.2

/-- **The entry's regions apart**, part by part. -/
structure Aparts (c : NC) : Prop where
  nw_stk : NoWrap c.stk.1 c.stk.2
  nw_obj : ∀ q ∈ c.objs, NoWrap q.1 q.2
  nw_hb : ∀ q ∈ c.hb, NoWrap q.1 q.2
  nw_tr : ∀ q ∈ c.tr, NoWrap q.1 q.2
  nw_pool : ∀ q ∈ poolsR, NoWrap q.1 q.2
  stk_obj : ∀ q ∈ c.objs, Ap c.stk q
  stk_hb : ∀ q ∈ c.hb, Ap c.stk q
  stk_tr : ∀ q ∈ c.tr, Ap c.stk q
  stk_pool : ∀ q ∈ poolsR, Ap c.stk q
  objs : c.objs.Pairwise Ap
  obj_hb : ∀ a ∈ c.objs, ∀ b ∈ c.hb, Ap a b
  obj_tr : ∀ a ∈ c.objs, ∀ b ∈ c.tr, Ap a b
  obj_pool : ∀ a ∈ c.objs, ∀ b ∈ poolsR, Ap a b
  hb_tr : ∀ a ∈ c.hb, ∀ b ∈ c.tr, Ap a b
  hb_pool : ∀ a ∈ c.hb, ∀ b ∈ poolsR, Ap a b
  tr_pool : ∀ a ∈ c.tr, ∀ b ∈ poolsR, Ap a b

end

public section

variable [Kraken.Labels] {c : NC}

omit [Kraken.Labels] in
theorem Ap.symm {a b : Region} (h : Ap a b) : Ap b a := Or.symm h

/-- **`NextPre.apart` unfolded** through `Disjoint` and the lists' parts. -/
theorem NC.aparts (he : c.Entry) : Aparts c := by
  obtain ⟨hnw, hp⟩ := he.apart
  obtain ⟨h1, -, h1p⟩ := List.pairwise_append.mp hp
  obtain ⟨h2, -, h2t⟩ := List.pairwise_append.mp h1
  obtain ⟨h3, -, h3h⟩ := List.pairwise_append.mp h2
  obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h3
  have hs : c.stk ∈ c.stk :: c.objs := List.mem_cons_self ..
  have ho : ∀ q ∈ c.objs, q ∈ c.stk :: c.objs := fun q hq => List.mem_cons_of_mem _ hq
  refine ⟨hnw _ (by simp), fun q hq => hnw q (by simp [hq]), fun q hq => hnw q (by simp [hq]),
    fun q hq => hnw q (by simp [hq]), fun q hq => hnw q (by simp [hq]), h4,
    fun q hq => h3h _ hs q hq, fun q hq => h2t _ (List.mem_append_left _ hs) q hq,
    fun q hq => h1p _ (List.mem_append_left _ (List.mem_append_left _ hs)) q hq, h5,
    fun a ha b hb => h3h a (ho a ha) b hb,
    fun a ha b hb => h2t a (List.mem_append_left _ (ho a ha)) b hb,
    fun a ha b hb => h1p a (List.mem_append_left _ (List.mem_append_left _ (ho a ha))) b hb,
    fun a ha b hb => h2t a (List.mem_append_right _ ha) b hb,
    fun a ha b hb => h1p a (List.mem_append_left _ (List.mem_append_right _ ha)) b hb,
    fun a ha b hb => h1p a (List.mem_append_right _ ha) b hb⟩

/-- A byte of a region apart from the call's stack is not on it. -/
theorem not_stack_of_ap (ha : Aparts c) {q : Region} (hnw : NoWrap q.1 q.2) (hap : Ap c.stk q)
    {i : Nat} (hi : i < q.2) :
    ¬ scratchRet c.m0 (c.S + nextFrame) (q.1 + BitVec.ofNat 64 i) :=
  not_inRange_of_apart ha.nw_stk hap.symm hi hnw

omit [Kraken.Labels] in
/-- The state's blocks are among the names' block and the table's regions. -/
theorem mem_blocks {b : Region} (hb : b ∈ c.h.blocks) : b ∈ c.hb ∨ b ∈ c.tr := by
  rcases List.mem_append.mp hb with h | h
  · exact .inl h
  · exact .inr (block_sub_regions h)

/-- A byte of a region apart from the names' block and the table's regions is in no old block. -/
theorem not_old_of_ap (ha : Aparts c) {q : Region} (hnw : NoWrap q.1 q.2)
    (hhb : ∀ b ∈ c.hb, Ap q b) (htr : ∀ b ∈ c.tr, Ap q b) {i : Nat} (hi : i < q.2) :
    ¬ Kit.InBlocks c.call.old (q.1 + BitVec.ofNat 64 i) := by
  rintro ⟨b, hb, hin⟩
  rcases mem_blocks hb with h | h
  · exact not_inRange_of_apart (ha.nw_hb b h) (hhb b h) hi hnw hin
  · exact not_inRange_of_apart (ha.nw_tr b h) (htr b h) hi hnw hin

/-- **The kit's entry**: the runtime's precondition, the state's blocks live and off the stack. -/
theorem NC.kit (he : c.Entry) : Kit.Entry c.call where
  rt := he.rt
  old_live b hb := (he.num.2.2.2.2.2.2.2 b hb).1
  old_stack b hb i hi := by
    have ha := NC.aparts he
    rcases mem_blocks hb with h | h
    · exact not_stack_of_ap ha (ha.nw_hb b h) (ha.stk_hb b h) hi
    · exact not_stack_of_ap ha (ha.nw_tr b h) (ha.stk_tr b h) hi

/-! ## Clean regions -/

omit [Kraken.Labels] in
theorem mapped_cat {d : DataMem} {a : BitVec 64} {n m : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) m) : Mapped d a (n + m) := fun i hi => by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [addr_add, show n + (i - n) = i by omega] at this

/-- **A caller's object is clean**, given its bytes data memory. -/
theorem obj_clean (he : c.Entry) {q : Region} (hq : q ∈ c.objs) (hmap : Mapped c.m0.dmem q.1 q.2) :
    Kit.Clean c.call q.1 q.2 := by
  have ha := NC.aparts he
  exact Kit.Entry.clean_of hmap (ha.nw_obj q hq)
    (fun i hi => he.objs _ ⟨q, List.mem_append_left _ (List.mem_append_left _ hq),
      inRange_of_lt _ hi⟩)
    (fun i hi => not_stack_of_ap ha (ha.nw_obj q hq) (ha.stk_obj q hq) hi)
    (fun i hi => not_old_of_ap ha (ha.nw_obj q hq) (ha.obj_hb q hq) (ha.obj_tr q hq) hi)

/-- **A pool is clean**, given its bytes data memory. -/
theorem pool_clean (he : c.Entry) {q : Region} (hq : q ∈ poolsR) (hmap : Mapped c.m0.dmem q.1 q.2) :
    Kit.Clean c.call q.1 q.2 := by
  have ha := NC.aparts he
  exact Kit.Entry.clean_of hmap (ha.nw_pool q hq)
    (fun i hi => he.objs _ ⟨q, List.mem_append_right _ hq, inRange_of_lt _ hi⟩)
    (fun i hi => not_stack_of_ap ha (ha.nw_pool q hq) (ha.stk_pool q hq) hi)
    (fun i hi => not_old_of_ap ha (ha.nw_pool q hq) (fun b hb => (ha.hb_pool b hb q hq).symm)
      (fun b hb => (ha.tr_pool b hb q hq).symm) hi)

/-- **What the function reads is clean**, given it does not wrap. -/
theorem rd_clean (he : c.Entry) {b : BitVec 64} {n : Nat} (hrd : ReadsIn c.rd b n)
    (hnw : NoWrap b n) : Kit.Clean c.call b n := by
  refine Kit.Entry.clean_of (fun i hi => (he.rdOk _ (hrd i hi)).1) hnw
    (fun i hi => (he.rdOk _ (hrd i hi)).2.1) (fun i hi => (he.rdOk _ (hrd i hi)).2.2.1)
    (fun i hi ⟨q, hq, hin⟩ => (he.rdOk _ (hrd i hi)).2.2.2 ⟨q, ?_, hin⟩)
  rcases List.mem_append.mp hq with h | h
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ h

omit [Kraken.Labels] in
/-- The words of a 32-byte header. -/
theorem mapped32 {d : DataMem} {a : BitVec 64} {v0 v1 v2 v3 : Nat} (h0 : WordAt d a 8 v0)
    (h1 : WordAt d (a + 8#64) 8 v1) (h2 : WordAt d (a + 16#64) 8 v2)
    (h3 : WordAt d (a + 24#64) 8 v3) : Mapped d a 32 :=
  mapped_cat (n := 24) (mapped_cat (n := 16) (mapped_cat (n := 8) h0.1 h1.1) h2.1) h3.1

omit [Kraken.Labels] in
/-- The words of a 24-byte header. -/
theorem mapped24 {d : DataMem} {a : BitVec 64} {v0 v1 v2 : Nat} (h0 : WordAt d a 8 v0)
    (h1 : WordAt d (a + 8#64) 8 v1) (h2 : WordAt d (a + 16#64) 8 v2) : Mapped d a 24 :=
  mapped_cat (n := 16) (mapped_cat (n := 8) h0.1 h1.1) h2.1

/-- **The base regions are clean**, none empty. -/
theorem base_clean (he : c.Entry) :
    ∀ r < 7, ∀ b n, (baseList c)[r]? = some (b, n) → Kit.Clean c.call b n ∧ 0 < n := by
  have hnum := he.num
  have hit := he.it
  intro r hr b n hb
  match r, hr, hb with
  | 0, _, hb => cases hb; exact ⟨(NC.kit he).frame_clean, by decide⟩
  | 1, _, hb =>
    cases hb
    exact ⟨obj_clean he (q := (c.it, 72)) (by simp [nextObjs]) hit.1, by decide⟩
  | 2, _, hb =>
    cases hb
    have hp := (he.pools _ (List.mem_cons_self ..)).1
    exact ⟨pool_clean he (q := (poolAddr, 16)) (by simp [poolsR, HashTable.poolRegions, nextPools])
      fun i hi => by rw [hp i (by simp at hi ⊢; omega)]; rfl, by decide⟩
  | 3, _, hb =>
    cases hb
    exact ⟨(NC.kit he).got_clean (by simp [runtimeSyms]), by decide⟩
  | 4, _, hb =>
    cases hb
    have ht := hnum.2.2.2.1
    exact ⟨obj_clean he (q := (c.a.map, 32)) (by simp [nextObjs])
      (mapped32 ht.ptr ht.mask ht.growth ht.items), by decide⟩
  | 5, _, hb =>
    cases hb
    have hv := hnum.1
    exact ⟨obj_clean he (q := (c.a.names, 24)) (by simp [nextObjs])
      (mapped24 hv.1 hv.2.1 hv.2.2.1), by decide⟩
  | 6, _, hb =>
    cases hb
    exact ⟨obj_clean he (q := (c.a.pr, 1)) (by simp [nextObjs]) hnum.2.2.2.2.2.1.1, by decide⟩

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
