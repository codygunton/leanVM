module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Swap

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: a born region

A cut's last region born at an edge (an own cell, an overlay bucket's cell, the pending counts'
slot) lies in a page or a block of the machine's tables at the cut:

- `out_blocks`, `out_cell`: its bytes are the callees' outer memory or were not data memory;
- `fresh_born`: it is `Fresh2` (data memory, apart from the frame, the segment, the lookup and
  the cut's other regions).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}

/-- **A byte of the tables' blocks at a cut** is the callees' outer memory or was not data
memory at the piece's entry. -/
theorem out_blocks
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d) {p : BitVec 64} (hp : InRegions hc.blocks p) :
    r.O p ∨ Unm r.m p := by
  rcases hs.src hp with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))

/-- **A byte of an own cell** is the callees' outer memory. -/
theorem out_cell {c : Nat} (hc : r.s.own c = true) (hcn : c < pageCells * r.c.n) {p : BitVec 64}
    (hp : InRange (cellAddr r.c.pg c) cellBytes p) : r.O p :=
  .inr (.inr (.inr (.inl ⟨c, hcn, hc, hp⟩)))

/-- **A cut's last region, born in a page or a block of the cut's tables**, is `Fresh2`, given
its bytes and its apartness from the cut's regions past the lookup. -/
theorem fresh_born (P : r.Pre) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rsFS ++ more)
    {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {g' : Nat → BitVec 64}
    (hg : Gh r.c r.isXor r.aa r.ab r.ac g')
    (hs : SegStep r.c.rt (r.c.S + 8) r.σ r.c.sa r.h r.s r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh r.tb
      r.W σc hc sc tbc r.m d) (hr : rspOf d = r.c.R) (hdf : d.df = false)
    {b : BitVec 64} {n : Nat} (hb : (B.regions g')[p]? = some (b, n)) (hn : 0 < n)
    {y : Region} (hy : y ∈ pageRegs r.c.pg r.c.n ++ hc.blocks)
    (hsub : ∀ q, InRange b n q → InRange y.1 y.2 q) (hnw : NoWrap b n) (hmap : Mapped d.dmem b n)
    (hout : ∀ i < n, r.O (b + BitVec.ofNat 64 i) ∨ Unm r.m (b + BitVec.ofNat 64 i))
    (hmid : ∀ q b2 n2, 3 ≤ q → q < p → (B.regions g')[q]? = some (b2, n2) → Apart b n b2 n2) :
    Fresh2 r.m d r.O B g' p := by
  have O := Seg.on P hs hr hdf
  have F := (Seg.frameOk P hs).1
  have H := O.held
  have hyR : y ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg hc r.c.gh sc.mem.g := by
    rcases List.mem_append.1 hy with h | h <;> simp [segRegions, h]
  have hnwy : NoWrap y.1 y.2 := H.disj.1 y hyR
  -- Apart from a region apart from `y`.
  have apY : ∀ {a : BitVec 64} {mm : Nat}, NoWrap a mm → 0 < mm → Apart y.1 y.2 a mm →
      Apart b n a mm := fun hnwa hm hap ↦
    apart_of_bytes (x := (b, n)) (b := (_, _)) hnw hnwa hn hm fun q h1 h2 ↦
      not_inRange_of_apart' hnwy hnwa hap (hsub q h1) h2
  refine fresh2_new (by rw [hlen]) hborn hb hmap hnw (fun r2 b2 n2 hne hb2 _ ↦ ?_)
    (fun i hi ↦ (hout i hi).imp id Option.isNone_iff_eq_none.1)
  have hlt : r2 < p + 1 := by
    rw [← hlen]
    rw [Cut.regions_get] at hb2
    exact (List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp hb2).choose_spec.1).1
  by_cases h3 : 3 ≤ r2
  · exact hmid r2 b2 n2 h3 (by omega) hb2
  · have hreg : B.regions g' = (r.c.R - 8#64, 2808) :: (r.c.sa, 272) ::
        (addrOf spill1Label, 16) :: more.map fun q ↦ (g' q.1, q.2) := by
      simp [Cut.regions, hrs, rsFS, hg.base, hg.sa, hg.lk]
    rw [hreg] at hb2
    interval_cases r2 <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · exact apY F.noWrap (by decide) (Hints.apart_symm (F.seg y hyR))
    · have hapS : Apart r.c.sa segBytes y.1 y.2 :=
        (List.pairwise_cons.mp H.disj.2).1 y (by
          rcases List.mem_append.1 hy with h | h <;> simp [h])
      exact apY (H.disj.1 _ List.mem_cons_self) (by decide) (Hints.apart_symm hapS)
    · obtain ⟨-, -, hlnw, -⟩ := lk_facts P.hf
      exact apY hlnw (by decide)
        (Hints.apart_symm ((O.segConsts.2 _ lk_mem).2 y hyR))

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
