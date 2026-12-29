module

public import ProverAsm.Runtime.X64.DispSite.Open
public import ProverAsm.Runtime.QuietKit
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import ProverX64V3Clmul.Trace.Append.Body.XLock
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Trace.Append.States
public import ProverX64V3Clmul.Runtime.WakeLoop
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Layout.X64.Build.PastL

/-!
# A dispatch of the build, whatever its job: the bytes that a job may use (x86-64)

The site itself is the generic one (`Runtime.X64.DispSite`). The state before the publication has the runtime and the
pool as `PastL` says, at any lines and with any blocks given back.

- `JobByte`: a byte that a job's claims may use at such a point; `JobByte.frame`, `JobByte.live`, `JobByte.fresh`: a
byte of the frame, of a live block, of a block handed out along the fragment.
- `PastLAt.fixedAt`, `PastLAt.statics`: what the fragment's code left as at the start, with the words that a dispatch
reads.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Runtime

export ProverAsm.Runtime.X64.DispSite (SiteC RV FrW ReadOnly findWrite_none inW_spec)

@[expose] public section

/-- **A site of the build**: the checks on its code, which is the build's, in its frame of 2888 bytes. -/
structure SiteB (C : SiteC) : Prop extends C.Ok where
  code : C.code = ProverX64V3Clmul.Prove.CpuProveExecution.code
  frame : C.N = 2888
  kn : C.kn = []

/-- **A byte that a job's claims may use** at `d`: data memory, none of the pool's, the runtime's or the workers'
scratches', and not on the stack below the frame. -/
structure JobByte [Kraken.Labels] (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  mapped : (d.dmem.get? q).isSome
  pool : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q
  off : OffRt σ T sc.tbs sc.off l q
  stack : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat)

end

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop} {q : BitVec 64}

/-- **What the fragment's code leaves as at the start.** -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.fixedAt {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l
    fr Ex σ d)
    (hm : (m0.dmem.get? q).isSome)
    (hb : ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange it 1 q)
    (hp : ¬ PoolMem pool wp T m0.dmem q ∧ ¬ (2 ≤ T ∧ LateMem σ0 T sc.tbs q)) (hr : ¬ InRegions (sc.regions T) q)
    (ht : ¬ InRegions a.taken q)
    (hx : ¬ TabB q) : d.dmem.get? q = m0.dmem.get? q := P.same q (by
  rintro ((h1 | h1 | h1 | (h1 | h1) | ⟨i, hi, h1 | h1⟩ | h1 | h1) | h1 | h1 | ⟨b, hb', h1⟩ | h1)
  · refine hb.2.1 ?_
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact hb.1 h1
  · exact unm_none h1 hm
  · exact hp.1 h1
  · exact hp.2 h1
  · exact hr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h1⟩
  · exact hr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact hb.1 h1
  · exact unm_none h1 hm
  · exact hb.2.2.1 h1
  · exact hb.2.2.2 h1
  · exact ht ⟨b, P.sub b hb', h1⟩
  · exact hx (P.tab q h1))

omit [Kraken.Labels] in
/-- The entry in a job's vtable is among the vtable's bytes that the build reads. -/
theorem vt_in {x : BitVec 64} (hq : InRange (x + BitVec.ofNat 64 vtableCall) 8 q) : InRange x (vtableCall + 8) q :=
    BarFix.sub hq (Nat.le_refl _)
    (by decide)

/-- The pool's memory is data memory off `POOL`, the statics and the words of the threads' code. -/
theorem pool_off (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    {v : Label × Label}
    (hv : v ∈ buildJobVtables) (hq : ReadOnly cell v.1 q) : ¬ PoolMem pool wp T m0.dmem q := by
  obtain rfl := h.2.2.2.2.1.two hT
  have PP := h.2.2.2.2.1.1.2.1 hT
  intro hin
  rcases hq with hq | hq | hq | hq
  · exact (PP.statics q hin).1 hq
  · exact ((h.2.2.2.2.1.2.2.2 hT).2.2 q hq).1 hin
  · exact (back_byte h hS8 (r := (addrOf v.1, vtableCall + 8)) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)))) (vt_in hq)).2
          (.inl (.inl hin))
  · exact (PP.statics q hin).2 hq

/-- **What a dispatch reads and nobody writes** is at any point as at the start: data memory, and none of the
runtime's,
of the frame and of `IN_TASK`. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.statics (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc
    a m0)
    (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) {v : Label × Label}
    (hv : v ∈ buildJobVtables)
    (hq : ReadOnly cell v.1 q) : d.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ Fragment.InFrag m0 2888
    q := by
  obtain rfl := h.2.2.2.2.1.two hT
  have hpo := pool_off h hS8 hT hv hq
  have stat : InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange cell 8 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → d.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧
          ¬ Fragment.InFrag m0 2888 q := fun hq ↦
        by
    have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hm := pool_mapped h hT hb
    have hf := pool_firm h hb hm
    refine ⟨P.same q ?_, hm, hx.2.2.1⟩
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hf.2 (P.tab q hy)
  rcases hq with (hq | hq | hq) | hq | hq | hq
  · exact stat (.inl hq)
  · exact stat (.inr (.inl hq))
  · exact stat (.inr (.inr (.inl hq)))
  · have hx := ro_byte h hT hq
    obtain ⟨-, -, -, h4, h5⟩ := h.frame.sharedApart.2.2.2.2.1 hT q hq
    refine ⟨P.fixedAt hx.2.2.2.2 ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩ ⟨hpo, fun hl ↦ ((h.2.2.2.2.1.2.2.2 hT).2.2 q hq).2
        hl.2⟩ h4
      ((h.entryOk hv).ro hT q hq) fun hin ↦ ?_, hx.2.2.2.2, hx.2.2.1⟩
    have := congrArg Prod.snd (List.mem_singleton.1
        (h5 _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)) hin))
    exact absurd this (by show ¬ 56 = 16; decide)
  · have hq := vt_in hq
    have hvm : (addrOf v.1, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables :=
      List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)
    have hr : (addrOf v.1, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
            List.mem_append_left _ (List.mem_append_left _ hvm)
    have hb := back_byte h hS8 hr hq
    have hs := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (addrOf v.1, vtableCall + 8)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hvm)))
    have hm := BarFix.mapped hs.1 hq
    refine ⟨P.fixedAt hm hb.1 ⟨hpo, fun hl ↦ hb.2 (lateMem_bytes hl.1 hl.2)⟩ (back_scratch h hr hq) (back_taken h hr hq)
        fun hin ↦ ?_, hm, hb.1.2.2.1⟩
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_cons_self, hin⟩
      ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hq⟩
  · exact stat (.inr (.inr (.inr hq)))

/-! ## The bytes of a job -/

/-- The frame's byte at `F + c`. -/
theorem frame_iff (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    InRange (rspOf m0) 2888 q ↔ (rspOf m0).toNat ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 2888 :=
        Sym.inRange_iff h.frame.2.1

/-- What is not on the runtime's side at the start, and not loose, is off the runtime at a later point. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.offRt {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr
    Ex σ d)
    (hl : ¬ LooseF σ0 T sc fr m0 q)
    (hg : GotApart q 1) (hr : ¬ InRegions (sc.regions T) q) : OffRt σ T sc.tbs sc.off l q :=
  ⟨fun ho ↦ hl (P.own q ho), hg, fun i hi hs ↦
      hs.elim (fun hs ↦ hr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hs⟩)
    fun hs ↦ hl (P.lines i hi q hs)⟩

/-- **A byte of the frame.** -/
theorem JobByte.frame (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) (hq : InRange (rspOf m0) 2888 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q := by
  have hf : Fragment.InFrag m0 2888 q := h.frame.inFrag_iff.2 (by have := (frame_iff h).1 hq; omega)
  obtain ⟨-, h2, h3⟩ := P.inFrag h hS8 hf
  exact ⟨h3, fun hb ↦ (pool_byte h hb).2.2.1 hf, P.offRt (fun hx ↦ (frame_firm h hS8 (.inl hf)).2 (loose_mono P.sub hx))
      h2 (h.frame.byte hf).2,
    fun hx ↦ by
    have := (frame_iff h).1 hq
    omega⟩

/-- **A byte of a live block** that is no worker's line. -/
theorem JobByte.live {it : BitVec 64} (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec 64 ×
    Nat}
    (hb : b ∈ σ.live)
    (hn : ∀ i < T, b ≠ lineBlock (l i)) (hq : InRange b.1 b.2 q) (hp : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q)
    (hs : ¬ ((rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat)) : JobByte S σ0 T pool wp cell sc m0 l σ d
    q := by
  obtain ⟨hla, hld, hlm⟩ := P.rt.1.2.1
  refine ⟨BarFix.mapped (hlm b hb).1 hq, hp, ⟨fun ho ↦ ?_, gotApart_byte (P.rt.1.2.2.2.1 _ hb) hq, fun i hi hin ↦ ?_⟩,
      hs⟩
  · have := hla b hb _ hq
    rw [BarFix.at_off] at this
    exact this ho
  · obtain ⟨-, t2, -, -, -, -, t7⟩ := P.tls i hi
    rcases hin with hin | hin
    · exact t7 q (.inl hin) b hb hq
    · exact live_not_both P.rt.1.2.1 hb (t2 (line_pos hin)) (hn i hi) hq hin

/-- The pool's bytes are data memory at the start, for every thread count. -/
theorem pool_isSome (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hq : PoolBytes σ0 T pool wp
    cell
    sc.tbs m0.dmem q) :
    (m0.dmem.get? q).isSome := by
  by_cases hT : 2 ≤ T
  · exact pool_mapped h hT hq
  obtain ⟨_, _, ht0, ht8, ht16, -, -⟩ := h.2.2.2.2.1.topo
  have hpm := h.2.2.2.2.1.mapped
  have hnp := h.2.2.2.2.1.noPanic
  have hid := h.2.2.2.2.1.worker
  have htls := h.2.2.2.2.1.tls
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨h2, -⟩ | hq⟩ | ⟨h2, -⟩
  · exact absurd hq.1 hT
  · obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    have hi : i < 20 := hi
    by_cases h8 : i < 8
    · exact ht0.1 i h8
    by_cases h16 : i < 16
    · have := ht8.1 (i - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add, show 8 + (i - 8) = i by omega] at this
    · have := ht16.1 (i - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add, show 16 + (i - 16) = i by
          omega] at this
  · exact BarFix.mapped hpm hq
  · exact BarFix.mapped hid.1 hq
  · exact BarFix.mapped hnp.1 hq
  · exact absurd h2 hT
  · exact ((htls i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact absurd h2 hT

/-- **A byte of a block handed out along the fragment.** -/
theorem JobByte.fresh (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hn : ∀ i < T, b ≠ lineBlock (l i)) (hq : InRange b.1 b.2 q) (hl : LooseF σ0 T sc fr m0 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q := by
  have ha := loose_mono P.sub hl
  refine .live P hb hn hq (fun hx ↦ ?_) fun hx ↦ ?_
  · exact (pool_firm h hx (pool_isSome h hx)).1 ha
  · refine (stack_firm h (q := q) ?_).2 ha
    have h1 := h.rtPre.1.1
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega

end

section
variable {C : SiteC} {m0 : MachineData} {q : BitVec 64}

theorem frW_frame (hC : SiteB C) (hq : FrW C (rspOf m0) q) : InRange (rspOf m0) 2888 q :=
  hC.frame ▸ ProverAsm.Runtime.X64.DispSite.frW_frame hC.toOk hq

end

end

end ProverAsm.Layout.X64.Build.Disp
