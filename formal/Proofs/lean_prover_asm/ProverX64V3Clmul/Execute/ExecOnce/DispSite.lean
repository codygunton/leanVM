module

public import ProverX64V3Clmul.Execute.ExecOnce.DispTopo
public import ProverX64V3Clmul.Runtime.DispKit.InitSite
public import ProverAsm.Runtime.DispatchRt

/-!
# `execute_once` (x86-64): the state before the pool's setup, from the entry to `Plan::new`'s dispatch

`Plan::new`'s dispatch (`tlsC`) needs the pool's facts at its head: `EoUninitSite` where `TOPOLOGY` is set up,
`EoTopoSite` in a fresh process. Here both come from the function's entry (`EoSetupEntry`), since the code from the
entry to `tlsC` writes only its stack, its own blocks and the runtime's memory:

- `eo_kept_at`: a byte that is data memory at the entry, not the runtime's and off the call's stack, is unchanged;
- `eoSetup_tlsC`: the run's state (`SetupAt`) and the site's facts (`SetupSite`) at `tlsC`;
- `eoUninitSite_of_entry`, `eoTopoSite_of_entry`: the two hypotheses of `eo_disp_uninit` and `eo_disp_topo`.

`EoSetupEntry` is open. Producers: `setup` and `off`, the precondition of `execute_once` (`ProveStateUninit`,
`PoolEnv.Off`); `layout`, addresses of the linked image; `liveOff` and `vtOff`, the end statements' premise that the
live blocks are off the stack and the image, carried by the callers.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Runtime (FromRt)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)

@[expose] public section

/-- **The pool not set up at `execute_once`'s entry**, for the dispatcher's words that `X` names: the run's state
(`SetupAt`) in the entry's memory; the static layout; the dispatcher is worker `0`; the bytes a setup reads or writes
off the call's stack; the live blocks off that stack; the job's vtable slot none of those bytes and in no live
block. -/
structure EoSetupEntry [Kraken.Labels] (c : Call) (X : DispPool) (line : BitVec 64 × Nat) : Prop where
  setup : SetupAt c.σ X.it X.cell X.tbs X.off line c.m0.dmem
  layout : SetupLayout X.it X.cell (scratchCell (X.tbs 0) X.off)
  w0 : X.w0 = 0
  off : ∀ q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q → ¬ scratchRet c.m0 (c.S + frameSize) q
  liveOff : ∀ b ∈ c.σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet c.m0 (c.S + frameSize) q
  vtOff : ∀ i < 8, ¬ SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off)
      (addrOf eoK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
    ∀ b ∈ c.σ.live, ¬ InRange b.1 b.2 (addrOf eoK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

end

public section

private theorem addr_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

private theorem addr_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  have := h (q - a).toNat hq
  rwa [addr_off] at this

private theorem sub_nat (x : BitVec 64) {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `n` bytes below `r` and the `8` from it do not wrap around. -/
private theorem span_le {r n : Nat} (h : n ≤ r) (h8 : r + 8 ≤ 2 ^ 64) : r - n + (n + 8) ≤ 2 ^ 64 := by
  rw [← Nat.add_assoc, Nat.sub_add_cancel h]
  exact h8

/-- The bytes a setup reads or writes are data memory. -/
theorem setupBytes_mapped [Kraken.Labels] {σ : RtState} {it cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
    {line : BitVec 64 × Nat} {d : DataMem} (h : SetupAt σ it cell tbs off line d) {q : BitVec 64}
    (hq : SetupBytes it cell (scratchCell (tbs 0) off) q) : (d.get? q).isSome := by
  rcases hq with (hq | hq | hq | hq | hq) | hq
  · exact mapped_in h.topoMap hq
  · exact mapped_in h.poolMap hq
  · exact mapped_in h.noPanic.1 hq
  · have := h.inTask.1 0 Nat.zero_lt_one
    rw [addr_zero] at this
    rw [hq]
    exact this
  · exact mapped_in h.cellW.1 hq
  · exact mapped_in (h.tls 0 Nat.zero_lt_one).1.2.2.2.2.2.2.2.2.1 hq

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}

/-- **A byte of the entry's at `tlsC`**: one that was data memory, not the runtime's and off the call's stack. -/
theorem eo_kept_at (he : Entry c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtC k c tlsC P g st) {q : BitVec 64} (hm : (c.m0.dmem.get? q).isSome)
    (ho : ¬ c.σ.own q) (hs : ¬ scratchRet c.m0 (c.S + frameSize) q) :
    st.data.dmem.get? q = c.m0.dmem.get? q := by
  have ha : c.fr.Area q 1 := by
    refine ⟨fun i hi ↦ ?_, by unfold NoWrap; have := q.isLt; omega,
      ProverX64V3Clmul.Trace.apart_of_not_inRange (Nat.succ_pos _) Nat.one_pos fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain rfl : i = 0 := by omega
      rw [addr_zero]
      exact hm
    · obtain rfl : i = 0 := by omega
      rw [addr_zero]
      exact hs
    · obtain rfl : i = 0 := by omega
      rw [addr_zero]
      exact ho
  have := area_same he (more := []) rfl rfl hA ha (i := 0) Nat.zero_lt_one
  rwa [addr_zero] at this

/-- **The state before the pool's setup and the site's facts at `tlsC`**, from the entry: the setup's bytes as at the
entry, the runtime at `σc` there. -/
theorem eoSetup_tlsC (he : Entry c) (hv : EoVt c) (hS8 : 8 ≤ c.S) {X : DispPool} {line : BitVec 64 × Nat}
    (hE : EoSetupEntry c X line) {tb : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    ∃ σc, SetupAt σc X.it X.cell X.tbs X.off line st.data.dmem ∧ SetupSite eoK (eoCtx c X) σc st.data ∧
      RtAt c.rt σc st.data.dmem ∧ ∀ q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q →
        st.data.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨σ', bl, hrt, -⟩ := hA.p.rt
  have hk : Kept c.m0.dmem st.data.dmem := hA.kept
  obtain ⟨⟨hR, htop, hmap⟩, -, -, hsc, -, hgo⟩ := id he.ok
  have hR' : c.S + frameSize ≤ (rspOf c.m0).toNat := hR
  have hSF : c.S + 2896 ≤ (rspOf c.m0).toNat := hR
  have hRt : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := htop
  have hag : ∀ q, SetupBytes X.it X.cell (scratchCell (X.tbs 0) X.off) q →
      st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦
    eo_kept_at he hA (setupBytes_mapped hE.setup hq) (hE.setup.own q hq) (hE.off q hq)
  -- A byte that was data memory and not the runtime's is none the allocator hands out.
  have hheap : ∀ q, c.fr.Heapish q → (c.m0.dmem.get? q).isSome → ¬ c.σ.own q → False := fun q hh hm ho ↦ by
    rcases hh with h | h
    · exact ho h
    · have h' : (c.m0.dmem.get? q).isNone := h
      rw [Option.isNone_iff_eq_none.mp h'] at hm
      cases hm
  have hfrom : ∀ q, c.fr.Heapish q → FromRt c.σ c.m0.dmem q := fun q hh ↦ hh.elim .inl fun h ↦ .inr (.inl h)
  have hlive : ∀ b ∈ σ'.live, b ∈ c.σ.live ∨ ∀ q, InRange b.1 b.2 q → c.fr.Heapish q := fun b hb ↦ by
    rcases (hrt.live b).mp hb with h | h
    · refine .inr fun q hq ↦ ?_
      have := hrt.heapish h (q - b.1).toNat hq
      rwa [addr_off] at this
    · exact .inl h
  -- The kit's stack is the call's.
  have hbase : c.fr.base.toNat = (rspOf c.m0).toNat - 2896 := sub_nat _ (by omega)
  have hlo : (c.fr.base - BitVec.ofNat 64 c.S).toNat = c.fr.base.toNat - c.S := sub_nat _ (by omega)
  have hb8 : (c.fr.base - 8#64).toNat = c.fr.base.toNat - 8 := sub_nat _ (by omega)
  have e1 : c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) := by
    apply BitVec.eq_of_toNat_eq
    rw [hlo, hbase, sub_nat _ hR']
    show (rspOf c.m0).toNat - 2896 - c.S = (rspOf c.m0).toNat - (c.S + 2896)
    omega
  have e2 : c.S - 8 + eoK.fsz = c.S + frameSize + 8 := by
    show c.S - 8 + 2912 = c.S + 2896 + 8
    omega
  have hStk : ∀ q, eoK.Stk (eoCtx c X) q ↔ scratchRet c.m0 (c.S + frameSize) q := fun q ↦ by
    show InRange (c.fr.base - BitVec.ofNat 64 c.S) (c.S - 8 + eoK.fsz) q ↔
      InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) q
    rw [e1, e2]
  have hstM : ∀ q, eoK.Stk (eoCtx c X) q → (c.m0.dmem.get? q).isSome := fun q hq ↦
    mapped_in hmap ((hStk q).mp hq)
  have hstO : ∀ q, eoK.Stk (eoCtx c X) q → ¬ c.σ.own q := fun q hq ↦ hsc q ((hStk q).mp hq)
  refine ⟨σ', hE.setup.step (congrFun hrt.threads.1 0) hk hag (fun h ↦ (hrt.live _).mpr (.inr h)) (fun b hb hnb q hq ↦ ?_)
    (fun q ho ↦ hfrom q (hrt.own q ho)), ?_, hrt.at', hag⟩
  · exact hfrom q (((hlive b hb).resolve_left hnb) q hq)
  exact {
    fr :=
      { S8 := hS8
        lo := by
          show (c.fr.base - BitVec.ofNat 64 c.S).toNat + (c.S - 8) = (c.fr.base - 8#64).toNat
          omega
        top := by
          show (c.fr.base - 8#64).toNat + 2912 ≤ 2 ^ 64
          omega
        f16 := by decide
        al := by
          show (c.fr.base - 8#64).toNat % 16 = 0
          have := he.align
          omega }
    stkMapped := fun q hq ↦ hk q (hstM q hq)
    stkOwn := fun q hq ho ↦ hheap q (hrt.own q ho) (hstM q hq) (hstO q hq)
    stkGot := fun l hl i hi hq ↦ hgo l hl i hi ((hStk _).mp hq)
    stkOff := fun q hq ↦ ⟨fun h ↦ hE.off q h ((hStk q).mp hq), fun b hb hin ↦
      (hlive b hb).elim (fun h ↦ hE.liveOff b h q hin ((hStk q).mp hq))
        fun h ↦ hheap q (h q hin) (hstM q hq) (hstO q hq)⟩
    vt := eoVt_at he hv hA
    vtOff := fun i hi ↦ by
      obtain ⟨hvm, hvnw, hvap, hvo⟩ := hv.2
      have hin : InRange (addrOf eoK.vt + BitVec.ofNat 64 vtableCall) 8
          (addrOf eoK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) := DispKit.inRange_of_lt _ hi
      have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) := by
        unfold NoWrap
        rw [sub_nat _ hR']
        exact span_le hR' hRt
      exact ⟨fun hq ↦ ProverAsm.Runtime.not_both_of_apart hvap hnw hvnw ((hStk _).mp hq) hin, (hE.vtOff i hi).1,
        fun b hb hq ↦ (hlive b hb).elim (fun h ↦ (hE.vtOff i hi).2 b h hq)
          fun h ↦ hheap _ (h _ hq) (hvm i hi) (hvo i hi),
        fun ho ↦ hheap _ (hrt.own _ ho) (hvm i hi) (hvo i hi)⟩ }

/-- **`Plan::new`'s dispatch's pool facts with `TOPOLOGY` set up and `POOL` not**, from the entry. -/
theorem eoUninitSite_of_entry (he : Entry c) (hv : EoVt c) (hS8 : 8 ≤ c.S) {X : DispPool} {line : BitVec 64 × Nat}
    (hE : EoSetupEntry c X line) (htopo : TopologyAt X.T c.m0.dmem) {tb : BitVec 64} :
    EoUninitSite k c X nc hs ctrl N tb := fun _ _ hA ↦ by
  obtain ⟨σc, hset, hsite, hrt, hag⟩ := eoSetup_tlsC he hv hS8 hE hA
  exact ⟨σc, line, HeadInvU.of_setup hsite hE.layout hset hrt
    (ProverX64V3Clmul.Runtime.TopologyAt.of_agree htopo fun i hi ↦
      hag _ (.inl (.inl (DispKit.inRange_of_lt _ (Nat.lt_of_lt_of_le hi (by decide)))))) hE.w0⟩

/-- **`Plan::new`'s dispatch's pool facts in a fresh process**, neither static set up, from the entry. `G` holds the
other bytes `TOPOLOGY`'s initializer may write (`KEYS`), apart from what the head reads. -/
theorem eoTopoSite_of_entry (he : Entry c) (hv : EoVt c) (hS8 : 8 ≤ c.S) {X : DispPool} {line : BitVec 64 × Nat}
    (hE : EoSetupEntry c X line) (htopo : TopologyUninit c.m0.dmem) {tb : BitVec 64} {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → ¬ eoK.Stk (eoCtx c X) q ∧ q ≠ X.it ∧ ¬ InRange X.cell 8 q ∧
      ¬ InRange (addrOf poolLabel) 16 q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧
      ¬ InRange (scratchCell (X.tbs 0) X.off) scratchCellBytes q ∧
      ∀ i < 8, q ≠ addrOf eoK.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) :
    EoTopoSite k c X nc hs ctrl N tb G := fun _ _ hA ↦ by
  obtain ⟨σc, hset, hsite, hrt, hag⟩ := eoSetup_tlsC he hv hS8 hE hA
  obtain ⟨s, hs3, hs0⟩ := htopo
  refine ⟨σc, line, HeadInvT.of_setup hsite hE.layout hset hrt
    ⟨s, hs3.of_agree fun i hi ↦ hag _ (.inl (.inl ?_)), hs0⟩ hE.w0 hG⟩
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact DispKit.inRange_of_lt _ (show 16 + i < 24 by omega)

end

#guard_axioms eoSetup_tlsC
#guard_axioms eoUninitSite_of_entry
#guard_axioms eoTopoSite_of_entry

end ProverX64V3Clmul.Execute.ExecOnce
