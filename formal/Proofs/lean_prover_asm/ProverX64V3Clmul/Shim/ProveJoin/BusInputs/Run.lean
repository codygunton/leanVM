import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.ToCall
import ProverAsm.Heavy

/-!
# From the commitment to the call of `prove_balance`: the run

`commit_run`: the steps of the stretch, one after the other, from 3748 to 4853.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.EntryImage (TablesImagePre)
open LeanVM.Protocol.Verifier (Placement)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- **The constants that the code of the stretch reads**, which nothing writes: the name's first letters, the tables' first columns and the spans. -/
structure Consts [Host] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop where
  cnt : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf cntL, 3)] ∧ BytesAt m0.dmem (addrOf cntL) [99, 110, 116]
  bases : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf basesL, 48)] ∧ BytesAt m0.dmem (addrOf basesL) basesB
  spans : ∀ c ∈ spanC, RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf c.1, 32)] ∧ BytesAt m0.dmem (addrOf c.1) (bytes8 c.2) ∧ (addrOf c.1).toNat % 32 = 0

/-- **The slices of the 210 columns**: of the stack for the placed columns and the slots of `q_keccak`, of their own buffers for the virtual ones. -/
def slicesV (P : List (Option Placement)) (qk tau : Nat) (q : BitVec 64) (bo : Nat → BitVec 64) (lo : Nat → Nat) (bi : Nat → BitVec 64) (li : Nat → Nat) : Nat → BitVec 64 × Nat := withV (withV (colV P qk tau q) 116 36 bo lo) 152 27 bi li

section
variable [Host] {pg pl q po pi bP bQ bC by' : BitVec 64} {len tau qk bl : Nat} {P : List (Option Placement)} {bo bi : Nat → BitVec 64} {lo li : Nat → Nat} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {ws ws' : List (Nat × Nat)}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **From 3748 to the call of `prove_balance`.** -/
theorem commit_run (hpl : Placed peCode k) (F : Libs rt S Sr) (E : Ends s0 k R) (C : Consts S σ T pool wp tb cell sc blocks rw m0) (N : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 2936 [] σ' own st) (hpc : st.pc = Host.addrOf (k + 3748)) (hd : st.data.dmem = d0)
    (L : Ws m0 d0 [(1904, bP.toNat), (1912, 59), (1928, bQ.toNat), (1936, 59), (1952, bC.toNat), (1960, 49)]) (w920 : WordAt d0 (fr m0 920) 8 9223372036854775800)
    (hpre : ∀ σ' own Xs st, Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 2944 Xs σ' own st → reg st.data .rdi = fr m0 480 → RtPre rt Sr σ' st.data → CallRule st.data → TablesImagePre rt Sr σ' st.data)
    (D : PlAt m0 own0 d0 pl q len tau P qk) (wp0 : WordAt d0 (fr m0 224) 8 pg.toNat) (DO : VirtAt m0 own0 d0 1848 36 po bo lo) (DI : VirtAt m0 own0 d0 1872 27 pi bi li) (hlo : ∀ j < 36, lo j < 2 ^ 64) (hli : ∀ j < 27, li j < 2 ^ 64)
    (Ro : RoAt S σ T pool wp tb cell sc blocks rw m0 [(pg, 152)]) (p1 : WordAt m0.dmem (pg + BitVec.ofNat 64 136) 8 by'.toNat) (p2 : WordAt m0.dmem (pg + BitVec.ofNat 64 144) 8 bl)
    (cont : ∀ st' σ'' own'' sl sp q0 q1 q2, MallocAligned 3360 sl → q0.toNat % 8 = 0 → q1.toNat % 8 = 0 → q2.toNat % 8 = 0 →
      AtBus rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 k (slicesV P qk tau q bo lo bi li) sl sp q0 q1 q2 bP bQ bC by' bl σ'' own'' st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine N.first H hpl F E hpc (hd ▸ L (1912, 59) (by simp)) (hd ▸ L (1936, 59) (by simp)) (hd ▸ L (1960, 49) (by simp)) hpre fun st1 σ1 own1 vP vQ vC tp tc ss A1 ↦ ?_
  refine Loop.all H hpl F E C.cnt.1 C.cnt.2 (fun st2 σ2 own2 vP vQ vC A2 ↦ ?_) 6 0 st1 σ1 own1 vP vQ vC rfl A1
  refine A2.rest H hpl F fun st3 σ3 own3 Z3 p3 a1 a2 ↦ ?_
  refine Z3.start H hpl F E p3 a1 a2 (Z3.now.first_word H w920 rfl (by omega)) fun st4 σ4 own4 bp hal Y4 p4 b1 b2 b3 b4 b5 b6 ↦ ?_
  refine Y4.one H hpl F p4 b2 b1 b3 b4 b5 b6 fun st5 Y5 p5 c1 c2 c3 c4 c5 ↦ ?_
  refine Y5.two H hpl F p5 c1 c2 c3 c4 c5 fun st6 Y6 p6 c1 c2 c3 c4 c5 ↦ ?_
  refine Y6.three H hpl F p6 c1 c2 c3 c4 c5 fun st7 Y7 p7 c1 c2 ↦ ?_
  refine Y7.freed H hpl F p7 c1 c2 fun st8 σ8 own8 N8 P8 V8 p8 c1 c2 c3 ↦ ?_
  refine Hold.one H hpl F E C.bases.1 C.bases.2 (bp := bp) ⟨N8, P8, fun _ h ↦ absurd h List.not_mem_nil, V8⟩ p8 c2 c3 fun st9 σ9 own9 q0 h0 H9 p9 d1 d2 d3 d4 d5 d6 ↦ ?_
  refine Hold.two H hpl F E C.bases.1 C.bases.2 H9 p9 d1 d2 d3 d4 d5 d6 fun st10 σ10 own10 q1 h1 H10 p10 d1 d2 d3 d4 d5 d6 ↦ ?_
  refine Hold.three H hpl F E C.bases.1 C.bases.2 H10 p10 d1 d2 d3 d4 d5 d6 fun st11 σ11 own11 q2 h2 H11 p11 d1 d2 d3 ↦ ?_
  refine Hold.vecs H hpl F H11 p11 d1 d2 d3 fun st12 σ12 own12 M12 p12 ↦ ?_
  refine Made.spans H hpl F E C.spans M12 p12 fun st13 σ13 own13 sp M13 S13 p13 ↦ ?_
  refine Made.slices H hpl F E D M13 S13 p13 fun st14 σ14 own14 sl ha M14 p14 ↦ ?_
  refine virt_out H hpl hlo DO M14 p14 wp0 fun st15 M15 p15 e1 e2 e3 e4 ↦ ?_
  refine virt_in H hpl hli DI M15 p15 e1 e2 e3 e4 fun st16 M16 p16 e1 e2 e3 e4 ↦ ?_
  exact M16.call H hpl Ro p1 p2 L p16 e1 e2 e3 fun st17 X ↦ cont st17 σ14 own14 sl sp q0 q1 q2 ha h0 h1 h2 X

end

#guard_axioms commit_run

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
