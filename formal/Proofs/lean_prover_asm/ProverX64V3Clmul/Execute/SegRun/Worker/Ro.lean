module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Call
public import ProverX64V3Clmul.Hints.Words

/-!
# The segment worker (x86-64): its read-only data

`SafeRo`: a byte that is data memory at the worker's entry, not the runtime's, off the worker's
stack, not what it writes, none of `TABLE`'s memory then. The shared reads (`reads_safe`) and the
read-only data its callees read (`walkConsts`, `ro_safe`; the kit's `WalkKit.ro` among them,
`kitRo_safe`) are `SafeRo`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt InRegions Region BlocksLive NotOwned)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)

@[expose] public section

/-- The bytes of `BytesAt` are data memory. -/
theorem BytesAt.mapped {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    {i : Nat} (hi : i < bs.length) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  rw [h i hi]; rfl

/-- `FROBENIUS`' 6144 bytes are data memory. -/
theorem frob_mapped {d : DataMem} {a q : BitVec 64} (h : Field.Inv.FrobeniusAt d a)
    (hq : InRange a 6144 q) : (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  have hb := h (i / 2048) (by omega) (i % 2048 / 8) (by omega) (i % 8) (by simp; omega)
  have e : a + BitVec.ofNat 64 (2048 * (i / 2048)) + BitVec.ofNat 64 (8 * (i % 2048 / 8)) +
      BitVec.ofNat 64 (i % 8) = a + BitVec.ofNat 64 i := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e] at hb
  rw [hb]; rfl

variable {T : Type}

section
variable [Kraken.Labels] {c : Call T}

/-- **A byte the worker only reads**: data memory at the entry, not the runtime's, off the worker's
stack, not what it writes, none of `TABLE`'s memory at the entry. -/
def Call.SafeRo (c : Call T) (q : BitVec 64) : Prop :=
  (c.m0.dmem.get? q).isSome ∧ ¬c.σ.own q ∧ ¬scratchRet c.m0 (c.S + workerFrame) q ∧ ¬c.W q ∧
    ¬c.TabW q

/-- A `SafeRo` byte is not what the runtime may hand out. -/
theorem Call.SafeRo.not_heapish {q : BitVec 64} (h : c.SafeRo q) : ¬c.fr.Heapish q := by
  rintro (ho | hu)
  · exact h.2.1 ho
  · have hu' : (c.m0.dmem.get? q).isNone := hu
    have := h.1
    rw [Option.isNone_iff_eq_none.mp hu'] at this
    exact absurd this (by simp)

variable (he : c.Entry)
include he

/-- What the worker reads, but the stack, is `SafeRo`. -/
theorem workerR_safe {q : BitVec 64}
    (hq : WorkerR c.K c.s c.p c.bs c.E c.hc c.hd c.ha c.hp c.hs c.lo c.hi c.pg c.n q) :
    c.SafeRo q :=
  ⟨(he.rOk q hq).1, (he.rOk q hq).2.1, (he.rOk q hq).2.2, fun hw ↦ (he.wOk q hw).1 hq,
    he.read_notTab hq⟩

/-- The worker's stack as numbers: `S + workerFrame` bytes below the entry's RSP, the frame's base
`workerFrame` below it. -/
theorem stack_nums : c.S + workerFrame ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) ∧
    c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame ∧
    (c.fr.base - BitVec.ofNat 64 c.S).toNat = c.fr.base.toNat - c.S := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := r4
  exact ⟨r1, r2, r3, r4, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)⟩

/-- A range apart from the worker's stack is apart from a callee's at the frame's base. -/
theorem apart_stack {d : MachineData} (hd : rspOf d = c.fr.base) {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)) (c.S + workerFrame + 8)) :
    Apart a n (rspOf d - BitVec.ofNat 64 c.S) (c.S + 8) := by
  obtain ⟨r1, r2, r3, r4, hs⟩ := stack_nums he
  unfold Apart at h ⊢
  rw [r3] at h
  rw [hd, hs, r4]
  omega

/-- **A read-only area of the worker's** (`ConstArea`), data memory and not written by it, is
`SafeRo`. -/
theorem area_safe {a : BitVec 64} {n : Nat} (h : Hints.ConstArea c.σ c.m0 (c.S + workerFrame) a n)
    (hm : ∀ i < n, (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome)
    (hw : ∀ q, InRange a n q → ¬c.W q) (hT : ∀ q, InRange a n q → ¬c.TabW q) {q : BitVec 64}
    (hq : InRange a n q) : c.SafeRo q := by
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  exact ⟨hm i hi, h.2.2 i hi, he.not_scratchRet_of_apart' h.2.1 h.1 hq, hw _ hq, hT _ hq⟩

/-- A read-only area at the callee's entry, none of its bytes the runtime's then. -/
theorem area_call {d : MachineData} (hd : rspOf d = c.fr.base) {σ' : RtState} {a : BitVec 64}
    {n : Nat} (h : Hints.ConstArea c.σ c.m0 (c.S + workerFrame) a n)
    (hown : ∀ i < n, ¬σ'.own (a + BitVec.ofNat 64 i)) : Hints.ConstArea σ' d c.S a n :=
  ⟨h.1, apart_stack he hd h.2.1, hown⟩

/-- The shared reads are `SafeRo`. -/
theorem reads_safe {q : BitVec 64} (hq : c.K.reads q) : c.SafeRo q :=
  workerR_safe he (.inr (.inl hq))

/-- **The read-only data `walk::<Segment>`'s callees read** (`walkConsts`): read-only areas of the
worker's, data memory. -/
theorem ro_area {r : Region} (hr : r ∈ walkConsts) :
    Hints.ConstArea c.σ c.m0 (c.S + workerFrame) r.1 r.2 ∧
      ∀ i < r.2, (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨hpo, hun, hcp, -, harea, hga, -⟩ := he.pools
  obtain ⟨⟨hlk, hfr, hfa⟩, hvt, hvo⟩ := he.hints
  unfold walkConsts at hr
  rcases List.mem_append.mp hr with hr | herr
  swap
  · -- the strings `ExecError::new` reads
    obtain ⟨hby, har⟩ := he.errConsts.1
    refine ⟨har r herr, fun i hi ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp herr
    exact BytesAt.mapped (hby p hp) hi
  rcases List.mem_append.mp hr with hr | hg
  · rcases List.mem_append.mp hr with hr | hs
    · rcases List.mem_append.mp hr with hl | hfv
      · obtain ⟨l, hlm, rfl⟩ := List.mem_map.mp hl
        obtain ⟨hb, -, ha⟩ := hlk l hlm
        have h16 : Field.Inv.spillBytes.length = 16 := rfl
        exact ⟨ha, fun i hi ↦ BytesAt.mapped hb (by rw [h16]; exact hi)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
        rcases hfv with rfl | rfl | rfl
        · exact ⟨hfa, fun i hi ↦ frob_mapped hfr.1 (inRange_of_lt _ hi)⟩
        · exact ⟨hvo, fun i hi ↦ hvt.1.1 i hi⟩
        · exact ⟨hfr.2.1.2, fun i hi ↦ hfr.2.1.1 i hi⟩
    · unfold SegWalk.segPoolRegions at hs
      rcases List.mem_append.mp hs with hs' | hsc
      · refine ⟨harea r hs', ?_⟩
        rcases List.mem_append.mp hs' with hp | hc
        · simp only [SegWalk.poolRegions, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact fun i hi ↦ BytesAt.mapped (hpo _ (by simp)).1 (by simp [SegWalk.poolBytes]; omega)
          · exact fun i hi ↦ BytesAt.mapped (hpo _ (by simp)).1 (by simp [SegWalk.poolBytes]; omega)
          · exact fun i hi ↦ BytesAt.mapped hun (by simp; omega)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
          exact fun i hi ↦ BytesAt.mapped (hcp p hp).1 hi
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hsc
        exact ⟨he.segConsts.2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩),
          fun i hi ↦ BytesAt.mapped (he.segConsts.1 p hp).1 hi⟩
  · rcases List.mem_cons.mp hg with hg | hk
    · subst hg
      exact ⟨hga, fun i hi ↦ by rw [he.emptyGroup hi]; rfl⟩
    · -- `KECCAK`'s tables
      obtain ⟨hkc, hka, -⟩ := he.keccakConsts
      refine ⟨hka r hk, fun i hi ↦ ?_⟩
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hk
      exact WalkMem.keccakRo_mapped hkc o ho i hi

omit he in
/-- **A region off `TABLE` in each of its states at the entry** (`OffTable`) holds no byte of
`TABLE`'s memory then. -/
theorem off_notTab {r : Region}
    (hoff : ∀ tb, Hints.DlogTableAt c.σ c.m0.dmem tb → Hints.OffTable tb [r])
    (hnw : NoWrap r.1 r.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬c.TabW q := by
  rintro ⟨tb, h1, hT⟩
  obtain ⟨h2, h3⟩ := hoff tb h1 r (List.mem_singleton_self _)
  rcases hT with hT | ⟨g, rfl, b, hb, hT⟩
  · exact apart_not_both h2 hnw h1.2.1 hq hT
  · have hb' := h3 g rfl b hb
    obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := h1
    exact apart_not_both hb' hnw (hbl b hb).2.2 hq hT

/-- **The read-only data is off `TABLE`** in each of its states at the entry: the lookups and
`FROBENIUS` (`ConstsOffTable`, the built table's `ConstsOff`), the vtable's word and the pools
(`roOff`), the static empty group (`table`), `KECCAK`'s tables and the strings (their own). -/
theorem ro_off {r : Region} (hr : r ∈ walkConsts) :
    ∀ tb, Hints.DlogTableAt c.σ c.m0.dmem tb → Hints.OffTable tb [r] := by
  intro tb htb r' hr'
  rw [List.mem_singleton.mp hr']
  have consts : ∀ hb, tb = some hb →
      Hints.ConstsOff (hb.blocks ProverAsm.Model.Hints.babyTable) := by
    rintro hb rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, hco⟩ := htb
    exact hco
  unfold walkConsts at hr
  rcases List.mem_append.mp hr with hr | herr
  swap
  · exact he.errConsts.2 tb htb _ herr
  rcases List.mem_append.mp hr with hr | hg
  · rcases List.mem_append.mp hr with hr | hs
    · rcases List.mem_append.mp hr with hl | hfv
      · obtain ⟨l, hlm, rfl⟩ := List.mem_map.mp hl
        exact ⟨he.roOff.1.1 l hlm, fun hb e b hbm ↦ ((consts hb e) b hbm).1 l hlm⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfv
        rcases hfv with rfl | rfl | rfl
        · exact ⟨he.roOff.1.frob, fun hb e b hbm ↦ ((consts hb e) b hbm).2.1⟩
        rotate_left
        · exact ⟨Apart.symm' he.hints.1.2.1.2.2, fun hb e b hbm ↦ ((consts hb e) b hbm).2.2⟩
        · exact he.roOff.2 tb htb _ (List.mem_cons_self ..)
    · exact he.roOff.2 tb htb _ (List.mem_cons_of_mem _ hs)
  · rcases List.mem_cons.mp hg with hg | hk
    swap
    · exact he.keccakConsts.2.2 tb htb _ hk
    subst hg
    obtain ⟨tb0, h0, -, -, -, hoffG, -⟩ := he.table
    rw [← Hints.dlog_unique h0 htb fun _ _ ↦ rfl]
    exact hoffG _ (List.mem_singleton_self _)

/-- **A byte of the read-only data is `SafeRo`.** -/
theorem ro_safe {r : Region} (hr : r ∈ walkConsts) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    c.SafeRo q :=
  area_safe he (ro_area he hr).1 (ro_area he hr).2
    (fun q hq hw ↦ (he.roApart r (List.mem_append_left _ hr) q hq).1 (.inl hw))
    (fun _ hq ↦ off_notTab (ro_off he hr) (ro_area he hr).1.1 hq) hq

/-- **A byte of the kit's read-only data is `SafeRo`** (`kitRo`). -/
theorem kitRo_safe {q : BitVec 64} (hq : InRegions c.K.ro q) : c.SafeRo q := by
  obtain ⟨r, hr, hin⟩ := he.kitRo q hq
  exact ro_safe he hr hin

end

/-- The read-only data's regions are not empty. -/
theorem walkConsts_pos [Kraken.Labels] : ∀ r ∈ walkConsts, 0 < r.2 := by
  intro r hr
  unfold walkConsts at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact errConstRegion_pos r hr
  simp only [SegWalk.segPoolRegions, SegWalk.poolRegions, HashTable.poolRegions,
    SegWalk.cachePools, SegWalk.segConsts, keccakRoRegions,
    WalkMem.keccakRoLabels_eq, List.map_cons,
    List.map_nil, List.mem_append,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  aesop

end

end ProverX64V3Clmul.Execute.SegRun.Worker
