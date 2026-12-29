module

public import ProverX64V3Clmul.Trace.Append.Body.TabFree

/-!
# At the next table's entry (x86-64)

`TabIn tb`: what the entry of the table after `tb` takes, for any way of `tb`'s dispatch and its frees. `NextAt tb nx`: the
machine at that entry (`kF`) with it, for the last runtime `σF` and the workers' lines `l`; with two threads or more the pool
between two dispatches (`PoolWayFreeNew`) and `l` none of the blocks of the tables from `nx` on or the parts' (`LinesOff`). Both the
inline path (`AtTDroppedAt.next`) and the pooled one end there.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the entry of the table after `tb` takes**, the runtime at `σF`, memory `d`: what the runtime's state keeps (`RsRt`);
the bytes that `tb`'s resize keeps (`Krd tb` but `IN_TASK`) as at the entry `m`, not the runtime's, in no live block; the parts'
blocks and the later tables' blocks live, their bytes as at the entry; `IN_TASK` `0`, not the runtime's, in no live block; the
frame's words that a table's loop keeps (`IN_TASK`'s address, the `RowSet`, the parts, their end and count); the tables up to
`tb` finished, the entry's saved registers and return address and the bytes that the call does not touch as at the entry (`OutAtOff`). -/
structure TabIn (tb : Tbl) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σF : RtState) (d : DataMem) : Prop where
  rs : RsRt rt S m C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 tb.H) σF d
  kr : ∀ q, (C.ghost m.dmem).Krd tb q ∧ ¬ InRange C.it 1 q →
    d.get? q = m.dmem.get? q ∧ ¬ σF.own q ∧ ¬ InLive σF q
  later : ∀ b, (b ∈ C.Bp ∨ ∃ t, tb.idx < t.idx ∧ b ∈ C.sfBlk t) →
    b ∈ σF.live ∧ ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q
  it0 : WordAt d C.it 1 0
  itOwn : ¬ σF.own C.it
  itLive : ¬ InLive σF C.it
  wTls : WordAt d (slot C.F 8) 8 C.it.toNat
  wSf : WordAt d (slot C.F 80) 8 C.sf.toNat
  wPp : WordAt d (slot C.F 88) 8 (C.Q tb).pp.toNat
  wLast : WordAt d (slot C.F 128) 8 ((C.Q tb).ent (C.Q tb).P).toNat
  wP : WordAt d (slot C.F 152) 8 (C.Q tb).P
  saved : OutAtOff (tb.idx + 1) S C m σF d

end

section
variable [Host]

/-- **At the entry `kF` of the table `nx` after `tb`** (`TabIn tb` there), the runtime at `σF`, the workers' lines `l`: RSP `F`,
RBX the `RowSet`, R14 the parts' array; with two threads or more `PoolWayFreeNew` and the lines `l` none of the blocks of the tables
from `nx` on or the parts'. -/
structure NextAt (tb nx : Tbl) (kF : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σF : RtState)
    (l : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  tin : TabIn tb rt S C m σF st.data.dmem
  way : 2 ≤ C.T → PoolWayFreeNew rt C m σF l st.data.dmem ∧ LinesOff C l nx
  pc : st.pc = Host.addrOf kF
  rsp : reg st.data .rsp = C.F
  df : st.data.df = false
  rbx : reg st.data .rbx = C.sf
  r14 : reg st.data .r14 = (C.Q tb).pp

end

end

public section

/-- Lines off the tables from `t` on are off those from a later table on. -/
theorem LinesOff.mono {C : CallG} {l : Nat → BitVec 64 × Nat} {t t' : Tbl} (hl : LinesOff C l t) (ht : t.idx ≤ t'.idx) :
    LinesOff C l t' := fun i hi hp ↦ ⟨fun t'' h' ↦ (hl i hi hp).1 t'' (Nat.le_trans ht h'), (hl i hi hp).2⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m m0 : MachineData} {tb nx : Tbl} {K : BitVec 64 → Prop}
  {fc : FixCuts} {kE kF : Nat} {ln : Nat → BitVec 64 × Nat}

/-- **What the next table's entry takes after a table's inline path and frees** (`AtTDroppedAt`, whose resize keeps `Krd tb` but
`IN_TASK`), with the machine's registers and `PoolWayNew` for two threads or more. -/
theorem AtTDroppedAt.tabIn {st : MachineState} (hs : AtTDroppedAt fc kE kF tb K rt S C m m0 ln st)
    (hK : ∀ q, (C.ghost m.dmem).Krd tb q ∧ ¬ InRange C.it 1 q → K q) :
    ∃ σF, TabIn tb rt S C m σF st.data.dmem ∧ (2 ≤ C.T → PoolWayNew rt C m σF ln st.data.dmem ∧ LinesOff C ln tb) ∧
      st.pc = Host.addrOf kF ∧ reg st.data .rsp = C.F ∧ st.data.df = false ∧ reg st.data .rbx = C.sf ∧
      reg st.data .r14 = (C.Q tb).pp := by
  obtain ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d203, stE, σ1, d1, σF, hE, -, -, -, hx, -, -, hpc, hrsp, hdf, hrbx,
    hr14, hrF, htab, hkr, hitF, hlat, w8, w80, w88, w128, w152, hway, hsv⟩ := hs
  obtain ⟨⟨-, -, -, -, -, -, hit, -⟩, -⟩ := hx
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  exact ⟨σF, ⟨hrF, fun q hq ↦ hkr q (hK q hq), hlat,
    hit.of_agree fun i hi ↦ (htab _ (.inl (inRange_off0 hi (by decide)))).1, (htab C.it (.inl hii)).2, hitF, w8, w80, w88,
    w128, w152, hsv⟩, fun hT ↦ ⟨hway hT, (hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT).2⟩, hpc, hrsp, hdf, hrbx, hr14⟩

/-- **The next table's entry after a table's inline path and frees** (`AtTDroppedAt.tabIn`), from the loop's start `m0`: with two
threads or more, if the dispatch lock is free, `Pool::entry` closed and the result mutex free at `m0`. -/
theorem AtTDroppedAt.next (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtTDroppedAt fc kE kF tb K rt S C m m0 ln st)
    (hK : ∀ q, (C.ghost m.dmem).Krd tb q ∧ ¬ InRange C.it 1 q → K q) (ht : tb.idx ≤ nx.idx)
    (hfr : 2 ≤ C.T → LockFree C m0.dmem ∧ EntryClosed C m0.dmem ∧ ResultFree C m0.dmem) :
    ∃ σF, NextAt tb nx kF rt S C m σF ln st := by
  obtain ⟨σF, x, hw, hpc, hrsp, hdf, hrbx, hr14⟩ := hs.tabIn hK
  refine ⟨σF, x, fun hT ↦ ?_, hpc, hrsp, hdf, hrbx, hr14⟩
  obtain ⟨hlf, hcl, hrf⟩ := hfr hT
  obtain ⟨h1, h2, h3⟩ := hs.free h hT hlf hcl hrf
  exact ⟨⟨(hw hT).1, h1, h2, h3⟩, (hw hT).2.mono ht⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.LinesOff.mono
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtTDroppedAt.tabIn
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtTDroppedAt.next
