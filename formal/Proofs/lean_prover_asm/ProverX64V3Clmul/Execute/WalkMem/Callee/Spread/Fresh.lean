module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Ctx
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `Mem::spread` (x86-64): what the run leaves alone

What the call reads besides the blocks it holds (its stack, `v`, the result, the sites, the
constants, `TABLE`) holds no byte a run may hand out (`SCtx.Src`). So it stays apart from every
block the run comes to hold (`SInv.apart_mem`, `SInv.tableOff`) and keeps its bytes
(`SInv.agree`).

- `SCtx.Pre.stack0`: a byte of the call's stack: mapped, not the runtime's, none of the `Mem`'s;
- `SCtx.Pre.notSrc`: a range of data memory, not the runtime's, apart from the `Mem`'s regions;
- `SInv.apart_mem`: such a range apart from the `Mem`'s regions now;
- `SInv.tableOff`: off `TABLE`'s memory now, as at the start;
- `SInv.agree`: its bytes as at the start, off the call's writes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte mem_tableNew)
open ProverAsm.Model.Hints (babyTable)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- **A byte of the call's stack**: mapped, not the runtime's, none of the `Mem`'s blocks. -/
theorem SCtx.Pre.stack0 (hP : c.Pre) {p : BitVec 64} (hp : scratchRet c.m0 c.T p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ0.own p ∧ ¬ InRegions c.B0 p := by
  have P := hP.1
  refine ⟨?_, P.rt.2.2.2.1 p hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  · have h := P.rt.1.2.2 _ hp
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h
  · have hap := P.stack b (List.mem_cons_of_mem _ hb)
    exact not_inRange_of_apart' (P.held.disj.1 b (List.mem_cons_of_mem _ hb))
      (Calib.frame_noWrap P.rt.1) hap hpb hp

/-- **A range of data memory, not the runtime's, apart from the `Mem`'s regions at the start**,
holds no byte a run may hand out. -/
theorem SCtx.Pre.notSrc (hP : c.Pre) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hm : Mapped c.m0.dmem a n) (ho : ∀ i < n, ¬ c.σ0.own (a + BitVec.ofNat 64 i))
    (hap : ∀ r ∈ c.hm0.blocks c.x0, Apart a n r.1 r.2) :
    ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i) := fun i hi ↦
  src_not_ext (ho i hi) (hm i hi) fun ⟨b, hb, hpb⟩ ↦
    not_inRange_of_apart' hnw (hP.1.held.disj.1 b (List.mem_cons_of_mem _ hb)) (hap b hb)
      (SegWalk.inRange_of_lt a hi) hpb

/-- No byte of `v` is one a run hands out. -/
theorem SCtx.Pre.v_ext (hP : c.Pre) : ∀ i < 24, ¬ c.Src (c.vp + BitVec.ofNat 64 i) := by
  obtain ⟨hom, honw, hoown, -, -⟩ := hP.2.2.1
  exact hP.notSrc honw hom
    (fun i hi ho ↦ hoown _ ⟨_, List.mem_singleton_self _, SegWalk.inRange_of_lt _ hi⟩ ho)
    (fun r hr ↦ (hP.2.2.2.1 r (List.mem_cons_of_mem _ hr)).2)

/-- **A range of data memory of no byte a run hands out stays data memory.** -/
theorem SInv.mapped_ext (h : SInv c s tmp m) (hP : c.Pre) {a : BitVec 64} {n : Nat} (hm : Mapped c.m0.dmem a n)
    (hx : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i)) : Mapped m.dmem a n := fun i hi ↦
  h.step.frame.1 _ (fun ho ↦ by
    by_cases hs : scratchRet c.m0 c.T (a + BitVec.ofNat 64 i)
    · exact ho.elim (hP.stack0 hs).2.1 (hP.stack0 hs).2.2
    · exact hx i hi ⟨ho.imp_right .inr, hs⟩) (hm i hi)

omit [Kraken.Labels] in
/-- **A handed block is apart from a range** of which no byte is one a run may hand out. -/
theorem apart_handed {σ : RtState} {m' : MachineData} {b : Region}
    (hd : Handed c.T c.σ0 σ (InRegions c.B0) c.m0 m' b.1 b.2) (hpos : 0 < b.2)
    {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (hext : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i)) : Apart a n b.1 b.2 :=
  Hints.apart_of_notIn hn hpos hnw fun j hj hin ↦ by
    have hsrc := handed_byte hd (SegWalk.inRange_of_lt b.1 hj)
    have hx := hext _ hin
    rw [base_off] at hx
    exact hx ⟨hsrc.1, hsrc.2.2⟩

/-- **A range of no byte a run hands out, apart from the start's `Mem`**, is apart from its
regions now. -/
theorem SInv.apart_mem (h : SInv c s tmp m) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap a n) (hext : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i))
    (hap : ∀ r ∈ memRegions c.ma c.hm0 c.x0, Apart a n r.1 r.2) :
    ∀ r ∈ memRegions c.ma s.hm s.x, Apart a n r.1 r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hap _ List.mem_cons_self
  · rcases h.step.handed r (List.mem_append_left _ hr) with h0 | hd
    · exact hap r (List.mem_cons_of_mem _ h0)
    · exact apart_handed hd (h.held.pos r hr) hn hnw hext

/-- A held block is apart from such a range. -/
theorem SInv.apart_held (h : SInv c s tmp m) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap a n) (hext : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i))
    (hap : ∀ r ∈ c.B0, Apart a n r.1 r.2) {b : Region} (hb : b ∈ s.hm.blocks s.x ++ tmp)
    (hpos : 0 < b.2) : Apart a n b.1 b.2 := by
  rcases h.step.handed b hb with h0 | hd
  · exact hap b h0
  · exact apart_handed hd hpos hn hnw hext

/-- **Off `TABLE`'s memory now** as at the start, for a range of no byte a run hands out. -/
theorem SInv.tableOff (h : SInv c s tmp m) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap a n) (hext : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i))
    (h0 : OffTable c.tb0 [(a, n)]) : OffTable s.tb [(a, n)] := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  obtain ⟨hT, hB⟩ := h0 _ List.mem_cons_self
  refine ⟨hT, fun hb htb b hbm ↦ ?_⟩
  cases ht0 : c.tb0 with
  | some h1 =>
    have e : s.tb = c.tb0 := h.step.table (by rw [ht0]; rfl)
    rw [e, ht0] at htb
    exact hB hb (ht0.trans htb) b hbm
  | none =>
    have hnew : b ∈ tableNew c.tb0 s.tb := by rw [ht0, htb]; exact hbm
    have ht := h.held.table
    rw [htb] at ht
    exact apart_handed (h.step.tableHanded b hnew)
      (babyBlocksPos hb ht.2.2.2.2.2.1.2.1 b hbm) hn hnw hext

/-- **Its bytes as at the start**: a range of data memory, not the runtime's, none of the start's
blocks, off `TABLE`'s memory and the call's writes. -/
theorem SInv.agree (h : SInv c s tmp m) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (ho : ∀ i < n, ¬ c.σ0.own (a + BitVec.ofNat 64 i)) (hm : Mapped c.m0.dmem a n)
    (hB : ∀ i < n, ¬ InRegions c.B0 (a + BitVec.ofNat 64 i)) (hT : OffTable s.tb [(a, n)])
    (hW : ∀ i < n, ¬ c.W (a + BitVec.ofNat 64 i)) :
    ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  refine h.same (ho i hi) (hm i hi) (hB i hi) ?_ (hW i hi)
  obtain ⟨hTa, hTb⟩ := hT _ List.mem_cons_self
  have ht := h.held.table
  rintro (hp | ⟨g, hg, b, hb, hpb⟩)
  · exact not_inRange_of_apart' hnw ht.2.1 hTa (SegWalk.inRange_of_lt a hi) hp
  · rw [hg] at ht
    exact not_inRange_of_apart' hnw (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hTb g hg b hb)
      (SegWalk.inRange_of_lt a hi) hpb

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
