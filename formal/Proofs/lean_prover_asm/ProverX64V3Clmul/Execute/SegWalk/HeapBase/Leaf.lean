module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Foot
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Entry
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Kit

/-!
# `heap_base::<Segment>` (x86-64): a walk's further regions and a leaf's machine step

- `Body0.off`: a part of a region of the machine but the segment is a further region of the walks'
  environment (`Off`);
- `Body0.wf1`: the environment with one further region, read-only or not, is well formed;
- `SegHeld.segW_notOwned`, `SegHeld.segW_got`: what a call on the segment writes is none of the
  runtime's nor a GOT slot;
- `Body.leaf`: a leaf of a body state writing the frame below the pushes and the machine, the
  machine's new value held after, is a body state of the new machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (mapped_sub noWrap_sub apart_sub)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

variable [Host] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData}

/-- **A part of a region of the machine but the segment** (`n` bytes at `o` of `r`) is a further
region of the walks' environment at a body state. -/
theorem Body0.offAt (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {r : Region}
    (hr : r ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail) {o n : Nat}
    (hle : o + n ≤ r.2) (hn : 0 < n) (hrd : ∀ i < n, c.E.Rd st.dmem (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    Off c.E c.F c.sa c.out st.dmem (r.1 + BitVec.ofNat 64 o) n := by
  have hr' : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g := List.mem_of_mem_tail hr
  have H := B.on.held
  have hnw := H.disj.1 r hr'
  have hT := P.T80'
  have hF := P.F_toNat
  have hW0 := P.W0_toNat
  have hS80 : c.S = c.T + 80 := rfl
  -- The segment's region is apart from the others.
  have hsa : Apart c.sa segBytes r.1 r.2 := by
    have hd := H.disj.2
    unfold segRegions at hd hr
    exact (List.pairwise_cons.1 hd).1 r hr
  -- The result is apart from the machine's regions after the run.
  obtain ⟨hmo, hnwo, hnoo, -, -⟩ := P.outOk
  have hpos : 0 < faultBytes := by decide
  have hout := B.step.apart_regions P.call.held hnwo hpos hmo
    (fun i hi ↦ hnoo _ ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Hints.inRange_off0 hi⟩)
    P.outSeg r hr'
  have hfr : Apart c.F frameBytes r.1 r.2 := by
    have := (B.window P).1 r hr'
    unfold Apart at *; unfold frameBytes; rw [hW0] at this; rw [hF]; omega
  exact ⟨mapped_sub (H.regions_mapped r hr') hle, noWrap_sub hnw hle hn,
    apart_symm' (apart_sub hnw hle hn (apart_symm' hfr)),
    apart_symm' (apart_sub hnw hle hn (apart_symm' hsa)),
    apart_symm' (apart_sub hnw hle hn (apart_symm' hout)), hrd⟩

/-- `offAt` of a region that the run may read. -/
theorem Body0.off (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {r : Region}
    (hr : r ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail) {o n : Nat}
    (hle : o + n ≤ r.2) (hn : 0 < n) (hrd : ∀ q, InRange r.1 r.2 q → c.E.Rd st.dmem q) :
    Off c.E c.F c.sa c.out st.dmem (r.1 + BitVec.ofNat 64 o) n :=
  B.offAt P hr hle hn fun _ hi ↦
    hrd _ (inRange_of_off (B.on.held.disj.1 r (List.mem_of_mem_tail hr)) hle (ProverAsm.Runtime.inRange_at _ hi))

omit [Host] in
/-- **The environment with one further region** is well formed. -/
theorem wf1 {E : RunCfg} {F sa out : BitVec 64} {d : MachineData} {b : BitVec 64} {n : Nat} {ro : List Nat}
    {rt0 : BitVec 64} (hb : Base E F sa out d.dmem) (ho : Off E F sa out d.dmem b n) :
    (henv F sa out d [(b, n)] ro (fun _ ↦ 0) rt0).WFRo :=
  henv_wf hb (fun e he ↦ by rw [List.mem_singleton.1 he]; exact ho) fun i hi _ j hj hji ↦ by
    simp only [List.length_singleton] at hi hj
    omega

/-- **A leaf's step**: a leaf of a body state, RSP at the frame's offset `8`, R14 the result and
R12 the segment, writing the frame below the pushes and what a call on the segment writes, its
machine `s2` (memory's table and the own cells kept) held after, is a body state of `s2`. -/
theorem Body.leaf (P : c.Pre) (B : Body c σ1 h1 s1 tb1 st) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {rt0 : BitVec 64} {S : SState} {st' : MachineData}
    (hwf : (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).WFRo)
    (hm : Match (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S st')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr14 : S.reg .r14 = some (.ptr 2 0))
    (hr12 : reg st' .r12 = c.sa) {s2 : SegMem GPow}
    (hX : ∀ p, Written (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0) S p →
      c.Low p ∨ SegW c.sa h1 s1.seg c.pg c.n p)
    (hh : SegHeld σ1 st'.dmem c.sa h1 s2 c.pg c.pgt c.ga c.n c.gh tb1)
    (hg : s2.mem.g = s1.mem.g) (hown : s2.seg.own = s1.seg.own) :
    Body c σ1 h1 s2 tb1 st' := by
  have H := B.on.held
  have hT := P.T80'
  have hS80 : c.S = c.T + 80 := rfl
  have hLsr : ∀ p, c.Low p → scratchRet c.m0 c.S p := fun p hp ↦ by
    have := hp.1; rw [P.scratch_iff] at this; rw [P.scratchRet_iff]; omega
  have hs : SegStep c.rt (c.T + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 c.Low σ1 h1 s2 tb1
      st st' :=
    SegStep.of_writes B.on.rt.2.1 B.on.rt.2.2.1 B.on.rt.2.2.2.2.1 H.live (hm.kept_ro hwf)
      (hm.sameOutside_ro hwf) (fun p hp ↦ (hX p hp).symm)
      (fun p hp ↦ (hX p hp).elim (fun h ↦ (B.stack1 P (hLsr p h)).2.1) fun h ↦ by
        obtain ⟨r, hr, hin⟩ := H.segW_notOwned h
        exact H.notOwned p ⟨r, hr, hin⟩)
      (fun l hl i hi hp ↦ (hX _ hp).elim (fun h ↦ P.call.rt.2.2.2.2.2 l hl i hi (hLsr _ h))
        fun h ↦ by
          obtain ⟨r, hr, hin⟩ := H.segW_notOwned h
          exact H.got r hr l hl i hi hin) hh hg
      fun p hp ↦ (hX p hp).elim (fun h ↦ (B.stack1 P (hLsr p h)).1) fun h ↦
        H.isSome_of_regions (H.segW_notOwned h)
  have hrsp' : rspOf st' = c.R - 72#64 := by
    rw [show rspOf st' = st'.regs.get64 .rsp from rfl, hm.regs .rsp _ hrsp]
    show (henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0).base 0 + BitVec.ofInt 64 8 = _
    rw [henv_base0]
    exact (B.rspF P).symm.trans B.rsp
  exact ⟨B.next P hs (fun _ h ↦ h) hrsp' (henv_reg_ptr hm henv_base2 hr14) (hm.df.trans B.df) hown,
    hr12⟩

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
