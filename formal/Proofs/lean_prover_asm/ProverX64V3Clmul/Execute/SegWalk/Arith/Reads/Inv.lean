module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Setup
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the machine between the cuts

The piece's context `RC` (the handler's `OpCtx`, the cells, the machine `s` at the piece's entry
`m` in the runtime `σ`, the tables `h` and `TABLE` `tb`) and its precondition `RC.Pre`
(`ReadsPre` and `Mid`'s witnesses). At each cut the machine is on its segment as some `sc`
(`RC.Seg`): a step from `m` whose own writes `RC.W` are the callees' stack and frame bytes off
the rows' area.

- `RC.Seg.on`, `RC.Seg.frameOk`: the machine on its segment at a cut, its frame apart;
- `RC.Seg.write`: the machine's own writes to the segment and the frame are a step;
- `RC.Seg.call`: a callee's `SegCallPost` from a call leaf is a step;
- `RC.Seg.mid`: `Mid` after the piece.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The piece's context**: the handler's, the cells, the machine `s` at the piece's entry `m`
in the runtime `σ`, the tables `h` and `TABLE` `tb`. -/
structure RC where
  c : OpCtx
  isXor : Bool
  aa : Nat
  ab : Nat
  ac : Nat
  s : SegMem GPow
  m : MachineData
  σ : RtState
  h : SegHdrs
  tb : Option GPowHdr

namespace RC

/-- The piece's handler context. -/
abbrev ctx (r : RC) : HCtx := pctx r.c r.σ r.h r.s r.tb r.m

/-- What the piece's callees write outside its cuts' regions, or what was not data memory. -/
def OutU [Kraken.Labels] (r : RC) (_ : Nat → BitVec 64) (p : BitVec 64) : Prop :=
  FrameAddress.Out r.ctx p ∨ Unm r.m p

/-- **The piece's own writes**: the callees' stack, frame bytes off the rows' area. -/
def W (r : RC) (p : BitVec 64) : Prop :=
  scratchRet r.m (r.c.S + 8) p ∨
    (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p)

/-- **The piece's precondition**: `ReadsPre` at `m`, `Mid`'s witnesses `σ`, `h`, `tb`. -/
structure Pre [Kraken.Labels] (r : RC) : Prop where
  pre : ReadsPre r.c r.isXor r.aa r.ab r.ac r.s r.m
  step : SegStep r.c.rt (r.c.S + 8) r.c.σ r.c.sa r.c.h r.c.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
    r.c.tb r.c.W r.σ r.h r.s r.tb r.c.m0 r.m
  rows : RowsAt r.σ r.m.dmem r.c.R r.s.seg r.c.rs
  on : SegOn r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.m
  fr : FrameOk r.σ r.m.dmem r.c.R r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
  lk : ∀ l ∈ lookupLabels, OffTable r.tb [(addrOf l, 16)]
  off : RowsOff r.c r.h r.s r.tb

/-- **The machine at `d` on its segment as `sc`**: a step from the piece's entry, the own ranges
kept, its tables `X`. -/
def Seg [Kraken.Labels] (r : RC) (sc : SegMem GPow) (X : SegHdrs → Prop) (d : MachineData) : Prop :=
  sc.seg.own = r.s.seg.own ∧ ∃ σc hc tbc, SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg
    r.c.pgt r.c.ga r.c.n r.c.gh r.tb r.W σc hc sc tbc r.m d ∧ X hc

end RC

end

public section

variable [Host] {r : RC}

namespace RC

/-- The piece's entry is a handler's frame. -/
theorem Pre.hf (P : r.Pre) : HFrame r.ctx := hframe P.pre.toMid P.on P.fr P.lk

/-- **The piece's writes are no read-only data.** -/
theorem Pre.W_ro (P : r.Pre) {p : BitVec 64} (hW : r.W p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  rcases hW with hs | ⟨hf, -⟩
  · obtain ⟨x, hx, -, hca, -⟩ := P.on.ro hro
    exact not_inRange_of_apart' hca.1 (stack_noWrap P.on.rt.1) hca.2.1 hx hs
  · have F := P.fr
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact not_inRange_of_apart' (P.on.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · rcases hin with hin | hin
      · exact not_inRange_of_apart' P.on.consts.2.2.1 hnwF F.frob hin hf
      · exact not_inRange_of_apart' P.on.consts.2.1.2.1.2.1 hnwF F.errno hin hf
    · exact not_inRange_of_apart' P.on.vtable.1.2 hnwF F.vtable hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact not_inRange_of_apart' (P.on.pool_solid (List.mem_append_right _ hx)).1 hnwF
        (F.segConsts x hx) hin hf

variable {sc sc' : SegMem GPow} {d d' : MachineData} {σc : RtState} {hc : SegHdrs}
  {tbc : Option GPowHdr}

/-- **At a cut the machine is on its segment**, RSP `R`. -/
theorem Seg.on (P : r.Pre)
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d)
    (hr : rspOf d = r.c.R) (hdf : d.df = false) :
    SegOn r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc d :=
  P.on.of_step hs (by rw [hr, P.pre.rsp]) hdf fun _ h ↦ P.W_ro h

/-- **At a cut the frame is apart from the machine.** -/
theorem Seg.frameOk (P : r.Pre)
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d) :
    FrameOk σc d.dmem r.c.R r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc ∧
      ∀ l ∈ lookupLabels, OffTable tbc [(addrOf l, 16)] :=
  FrameOk.of_step P.on P.fr P.lk hs

omit [Host] in
/-- A byte of what a call on the segment writes is in one of the machine's regions. -/
theorem segW_regions {sa : BitVec 64} {h : SegHdrs} {g : ProverAsm.Model.Segments.Segment}
    {pg : Nat → BitVec 64} {n : Nat} {ga pgt : BitVec 64} {gh : GPowHdr} {t : GPow} {p : BitVec 64}
    (hp : SegW sa h g pg n p) (hnw : ∀ i < n, NoWrap (pg i) (cellBytes * pageCells)) :
    InRegions (segRegions sa ga pgt n pg h gh t) p := by
  rcases hp with hp | ⟨b, hb, hin⟩ | ⟨k, hk, -, hin⟩
  · exact ⟨_, List.mem_cons_self, hp⟩
  · exact ⟨b, by simp [segRegions, hb], hin⟩
  · have hj : k / pageCells < n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hk
    refine ⟨(pg (k / pageCells), cellBytes * pageCells), ?_, inRange_of_off (hnw _ hj)
      (o := cellBytes * (k % pageCells)) (k := cellBytes) (by
        have := Nat.mod_lt k (show 0 < pageCells by decide)
        simp only [cellBytes] at *; omega) hin⟩
    simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))

/-- **The machine's own writes are a step**: from a cut's machine `d` on its segment as `sc`,
memory changed only in `X` (what a call on the segment writes) and frame bytes off the rows'
area, RSP and the direction flag kept, the machine `sc'` held after: the machine at `d'` is on
its segment as `sc'`. -/
theorem Seg.write (P : r.Pre) {X : SegHdrs → Prop} (hS : r.Seg sc X d) (hr : rspOf d = r.c.R) (hdf : d.df = false)
    {Y : BitVec 64 → Prop} (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun p ↦ Y p ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p))
    (hown : sc'.seg.own = sc.seg.own) (hg : sc'.mem.g = sc.mem.g)
    (hX : ∀ {σc hc tbc}, SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga
      r.c.n r.c.gh r.tb r.W σc hc sc tbc r.m d →
      (∀ p, Y p → SegW r.c.sa hc sc.seg r.c.pg r.c.n p) ∧
      SegHeld σc d'.dmem r.c.sa hc sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc) :
    r.Seg sc' X d' := by
  obtain ⟨hown0, σc, hc, tbc, hs, hXc⟩ := hS
  obtain ⟨hXw, hH⟩ := hX hs
  have O := Seg.on P hs hr hdf
  have F := (Seg.frameOk P hs).1
  have H := O.held
  have hnwP : ∀ i < r.c.n, NoWrap (r.c.pg i) (cellBytes * pageCells) := fun i hi ↦
    H.disj.1 _ (by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]
      exact .inr (.inr (.inr (.inl (.inl (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))))))
  have hs2 : SegStep r.c.rt (r.c.S + 8) σc r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
      r.W σc hc sc' tbc d d' :=
    SegStep.of_writes O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 H.live hk hw
      (fun p hp ↦ hp.elim (fun h ↦ .inl (hXw p h)) fun h ↦ .inr (.inr h))
      (fun p hp ho ↦ hp.elim
        (fun h ↦ H.notOwned p (segW_regions (hXw p h) hnwP) ho)
        fun h ↦ F.notOwned p ⟨_, List.mem_singleton_self _, h.1⟩ ho)
      (fun l hl i hi hp ↦ hp.elim
        (fun h ↦ by
          obtain ⟨x, hx, hin⟩ := segW_regions (ga := r.c.ga) (pgt := r.c.pgt) (gh := r.c.gh)
            (t := sc.mem.g) (hXw _ h) hnwP
          exact H.got x hx l hl i hi hin)
        fun h ↦ F.got l hl i hi h.1)
      hH hg
      fun p hp ↦ hp.elim (fun h ↦ H.isSome_of_regions (segW_regions (hXw p h) hnwP))
        fun h ↦ mapped_byte F.mapped h.1
  refine ⟨hown.trans hown0, σc, hc, tbc, (SegStep.trans P.on.rt.2.2.1 P.on.held.live hs hs2 hown0
    fun p h1 h2 ↦ absurd (by unfold scratchRet at h1 ⊢; rw [hr, ← P.pre.rsp]; exact h1) h2).mono
    fun p hp ↦ hp.elim id id, hXc⟩

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
