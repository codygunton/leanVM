module

public import ProverAsm.Layout.TableFill.CallPre
public import ProverX64V3Clmul.Runtime.DispKit.InitEntry
public import ProverX64V3Clmul.Runtime.DispKit.InitInl

/-!
# A table fill's dispatch with the pool not set up: the head

`headInvU_of`: at the head of a fill's dispatch with `POOL` not set up and two threads or more (`Entry` with fewer
workers than threads), the kit's facts before the setup (`HeadInvU`) on the context with `TOPOLOGY`'s threads
(`kctxT`). `POOL`'s 16 bytes, which the setup writes, are apart from what the kit reads by the entry's `slot`.
`AtHeadR.headU`, `AtHeadR.regsU`: the head's registers as the kit's head before the setup asks them.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (inRange_add)

public section

section
variable [Kraken.Labels] {c : Call}

/-- A shared byte before the setup is one of the context's shared bytes. -/
theorem shared_of_U (h0T : 0 < c.T) {O : Offs} {T : Nat} {d : DataMem} {q : BitVec 64}
    (h : SharedU (kctxT O c 0 T) (c.sc.lines 0) q) : (kctx O c 0).X.Shared c.sc.lines d q :=
  h.elim (fun h ↦ .inl (.inr (.inr ⟨0, h0T, h⟩))) .inr

/-- **The kit's facts at the head with the pool not set up**, the runtime the entry's and the dispatcher's scratch
holding the entry's line, in memory changed since the entry only on the call's stack and in `filled`. -/
theorem headInvU_of (he : Entry c) (hu : c.T ≠ c.Th) {O : Offs} (hO : FrameNums O c) {K : DispSite}
    (hK : K.fsz = O.fsz + 16) (hvt : (K.vt, K.tramp) ∈ tableFillVtables) {d : MachineData} {σc : RtState}
    (hd : HeadMem c σc d.dmem) : HeadInvU K (kctxT O c 0 c.Th) σc (c.sc.lines 0) d := by
  obtain ⟨hT1, hT2, -, hus, hnp, hpm, hpnw, hpgot, -, -, hwid, -, -⟩ := he.pool.fresh hu
  have h0T : 0 < c.T := hT1 ▸ Nat.one_pos
  have hst : ∀ {q}, K.Stk (kctxT O c 0 c.Th) q → scratchRet c.m0 c.S q := (kstk_iff hO hK 0).mp
  have hF := headOff_of he hO hK hd 0
  have hvt' := vt_head he hO hK hvt hd 0
  have hsh : ∀ {q}, SharedU (kctxT O c 0 c.Th) (c.sc.lines 0) q → (kctx O c 0).X.Shared c.sc.lines d.dmem q :=
    shared_of_U h0T
  have itw : InRegions c.ws c.it := ⟨_, it_ws_mem, ProverX64V3Clmul.DispKit.inRange_self _⟩
  have cellReg : ∀ {q}, InRange (scratchCell (c.sc.tbs 0) c.sc.off) scratchCellBytes q →
      InRegions (c.sc.regions c.T) q := fun h ↦ ⟨_, cell_mem h0T, h⟩
  exact {
    fr := ⟨hF.fr.1, hF.fr.2, hF.fr.3, hF.fr.4, hF.fr.5⟩
    stkMapped := hF.stkMapped
    stackX := fun q hq hs ↦ hF.stackX q hq (hsh hs)
    stkOwn := hF.stkOwn
    stkGot := hF.stkGot
    rt := hF.rt
    pub := pub_head he hd (ProverX64V3Clmul.Runtime.TopologyAt.of_agree he.pool.facts.1 fun i hi ↦
      keep_dr he hd (.inr (.inl (inRange_add _ hi)))) hwid (Nat.lt_of_lt_of_le Nat.zero_lt_two hT2)
    tls := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      obtain ⟨h1, h2, -, h4⟩ := tls_head he hd 0 h0T
      exact ⟨h1, h2, fun j hj hij ↦ absurd (show 0 = j by omega) hij, h4.1, h4.2.1,
        fun q hq ↦ ⟨(h4.2.2.1 q hq).1, (h4.2.2.1 q hq).2.1, fun j hj ↦ (h4.2.2.1 q hq).2.2 j (by omega)⟩, h4.2.2.2⟩
    scr := fun q hq ↦ ⟨fun hs ↦ (sc_off he (cellReg hq)).1 (hst hs), fun e ↦ (sc_off he (cellReg hq)).2 (e ▸ itw)⟩
    own := fun q hs ↦ ⟨(hF.own q (hsh hs)).1, fun hn ↦ (hF.own q (hsh hs)).2 fun i hi ↦ by
      obtain rfl : i = 0 := by have : i < c.T := hi; omega
      exact hn⟩
    mapped := fun q hs ↦ hF.mapped q (hsh hs)
    lineApart := fun q hq hp ↦ hF.linesApart 0 h0T q hq (.inr (.inr hp))
    vt := ⟨hvt'.1, fun i hi ↦ ⟨(hvt'.2 i hi).1, fun h ↦ (hvt'.2 i hi).2.1 (hsh h), (hvt'.2 i hi).2.2⟩⟩
    uninit := WordAt.of_agree hus fun i hi ↦ keep_dr he hd (.inr (.inr (.inl (by
      rw [show addrOf poolLabel + 8#64 + BitVec.ofNat 64 i = addrOf poolLabel + BitVec.ofNat 64 (8 + i) from
        add_add_ofNat _ _ _]
      exact inRange_add _ (by unfold poolStaticBytes; omega)))))
    noPanic := WordAt.of_agree hnp fun i hi ↦ keep_dr he hd (.inr (.inr (.inr (.inr (inRange_add _ hi)))))
    poolMap := fun i hi ↦ hd.1 _ (hpm i hi)
    poolNw := hpnw
    poolGot := hpgot
    poolOwn := fun q hq ho ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact (hd.2.2.2.2.1 _ ho).elim (he.slot hu _ (.inl hq)).2.1 (not_isNone_of_isSome (hpm i hi))
    poolOff := fun q hq ↦ by
      obtain ⟨h1, -, h3, -, h5, h6, h7⟩ := he.slot hu q (.inl hq)
      have hreg : ∀ r ∈ c.sc.regions c.T, InRange r.1 r.2 q → False := fun r hr hin ↦
        h6 ⟨r, by rwa [hT1] at hr, hin⟩
      have hws : ∀ {r}, r ∈ c.ws ++ roR → InRange r.1 r.2 q → False := fun {r} hr hin ↦
        h7 (.inr ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)), hin⟩)
      exact ⟨fun hs ↦ h1 (hst hs), fun e ↦ hws (List.mem_append_left _ it_ws_mem)
          (e ▸ ProverX64V3Clmul.DispKit.inRange_self _), h5, h3,
        fun h ↦ hreg _ (line_mem h0T) h, fun h ↦ hreg _ (cell_mem h0T) h, fun i hi e ↦
          hws (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (vt_mem hvt))))
            (e ▸ vt_slot hi)⟩ }

end

section
variable [Host] {K : DispSite} {k : Nat} {x : DispCtx} {n : Nat} {st : MachineState}

/-- **The kit's head before the setup** (`AtHeadU`) from the head's registers and facts. -/
theorem AtHeadR.headU (h : AtHeadR K k x n st) {σc : RtState} {line : BitVec 64 × Nat}
    (hU : HeadInvU K x σc line st.data) : AtHeadU K k x n st where
  pc := h.pc
  rsp := h.rsp
  it := h.it
  cnt := h.cnt
  nLt := h.nLt
  df := h.df
  nt := h.nt
  regs := h.regs
  fr := hU.fr
  frMapped := fun _ hi ↦ hU.stkMapped _ (hU.fr.frame_stack hi)
  frIt := fun _ hq e ↦ hU.it_stk (e ▸ hU.fr.frame_stk hq)
  frTopo := fun _ hq ht ↦ hU.stackX _ (hU.fr.frame_stk hq) (.inr (.inl (.inl ht)))
  topo := hU.pub.topo
  inTask := hU.pub.inTask
  topoNw := hU.pub.topoNw
  itStatics := hU.pub.itStatics

/-- **The registers the inline path reads** (`HeadRegsU`). -/
theorem AtHeadR.regsU (h : AtHeadR K k x n st) : HeadRegsU K x n st.data := ⟨h.it, h.cnt, h.regs, h.zt⟩

end

end

#guard_axioms headInvU_of

end ProverAsm.Layout.TableFill
