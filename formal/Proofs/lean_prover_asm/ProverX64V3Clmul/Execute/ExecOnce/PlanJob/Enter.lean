module

public import ProverX64V3Clmul.Execute.ExecOnce.DispInit
public import ProverX64V3Clmul.Execute.ExecOnce.Call0
public import ProverX64V3Clmul.Runtime.DispKit.SetupShared
public import ProverX64V3Clmul.Runtime.DispKit.ColdHeadU
public import ProverX64V3Clmul.Runtime.DispKit.OnceDone
public import ProverX64V3Clmul.Execute.ExecOnce.TopoKnownPart
public import ProverAsm.Contract.Prove.ReadyNames
import ProverX64V3Clmul.Execute.ExecOnce.Below

import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch, from 244 to its lock (262) or its inline path (371)

The head of the dispatch at the real runtime, for each state of the process: `TOPOLOGY` not detected or detected, no
pool or a pool set up. The setups of `TOPOLOGY` and
`POOL` run if their static is not initialized; the only stops are theirs (`ColdStop`).

- `RealAt`: what the walk knows of the real runtime `r` and of the shared memory `H` at a point; `RealAt.move`: after a
step that writes the stack and the setups' statics;
- `Entered`: from the point at 244 to the dispatch's head, with the setups done;
- `HeadS`: the state at the lock or at the inline path against this head: `IN_TASK` set, its address in the frame, the
registers kept;
- **`plan_enter`**: from 244 to the lock with the pool's names, or to the inline path, or to a stop.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove (RtMove Source)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableLabel tableBytes)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoH eoRs lvOf initKr)

@[expose] public section

/-- The call's stack and return address. -/
abbrev OnStk (c : Call) (q : BitVec 64) : Prop := scratchRet c.m0 (c.S + frameSize) q

/-- **What the head writes of the program's bytes**: the stack, and the setups' statics and thread-locals. -/
def HeadWr [Kraken.Labels] (c : Call) (tb q : BitVec 64) : Prop := OnStk c q ∨ ∃ o ∈ setupObjs, InRange (o.at tb).1
    (o.at tb).2 q

/-- **The real runtime and the shared memory at a point of the walk.** -/
structure RealAt [Kraken.Labels] (rt : Runtime) (c : Call) (tb : BitVec 64) (off : Nat) (Sh : Shared) (r : RtState)
    (H : BitVec 64 → Prop) (d : DataMem) : Prop where
  rt : RtAt rt r d
  sh : Sh.At r d H
  stk : ∀ q, OnStk c q → (d.get? q).isSome ∧ ¬ r.own q ∧ ¬ H q ∧ GotApart q 1
  img : ImageHere proveImage (c.S + frameSize) r tb off { c.m0 with dmem := d }

/-- **The dispatch's head `d1` with the setups done**, from the point `d` at 244: `T` threads. -/
structure Entered [Kraken.Labels] (rt : Runtime) (c : Call) (tb : BitVec 64) (off : Nat) (V : ExecVocab) (r : RtState)
    (H : BitVec 64 → Prop) (d : MachineData)
    (r1 : RtState) (H1 : BitVec 64 → Prop) (d1 : MachineData) (T : Nat) : Prop where
  lt : T < 2 ^ 64
  topo : TopologyAt T d1.dmem
  mv : RtMove (HeadWr c tb) (fun _ ↦ False) r d r1 d1
  real : RealAt rt c tb off V.Sh r1 H1 d1.dmem
  names : NameStep V (OnStk c) r H d r1 H1 d1
  up : ∀ q, H q → H1 q
  grow : ∀ q, H1 q → H q ∨ Source r d (fun _ ↦ False) q
  acct : ∀ b ∈ r1.live, b ∈ r.live ∨ ∀ q, InRange b.1 b.2 q → H1 q
  topoS : ¬ TopoCold d.dmem → TopoIs d.dmem d1.dmem
  frame : ∀ o, 48 ≤ o → o < frameSize + 8 → d1.dmem.get? (c.fr.base + BitVec.ofNat 64 o) = d.dmem.get?
      (c.fr.base + BitVec.ofNat 64 o)
  regs : d1.regs = d.regs
  df : d1.df = d.df

/-- **The state `s` after the head's walk**, against the head `d1`. -/
structure HeadS [Kraken.Labels] (c : Call) (tb : BitVec 64) (d1 s : MachineData) : Prop where
  rsp : rspOf s = c.fr.base + 8#64
  df : s.df = false
  kept : Kept d1.dmem s.dmem
  same : ∀ q, ¬ OnStk c q → q ≠ tb + addrOf inTaskDtpoffLabel → s.dmem.get? q = d1.dmem.get? q
  it : s.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 1
  frame : ∀ o, 48 ≤ o → o < frameSize + 8 → s.dmem.get? (c.fr.base + BitVec.ofNat 64 o) = d1.dmem.get?
      (c.fr.base + BitVec.ofNat 64 o)
  slot : WordAt s.dmem (c.fr.base + BitVec.ofNat 64 16) 8 (tb + addrOf inTaskDtpoffLabel).toNat
  regs : ∀ x ∈ initKr, reg s x = reg d1 x

/-- The kit's parameters before the pool is known. -/
def eoX [Kraken.Labels] (tb : BitVec 64) (off T : Nat) : DispPool :=
    ⟨T, 0, 0, tb + addrOf inTaskDtpoffLabel, tb + addrOf workerIdDtpoffLabel, 0, fun _ ↦ tb, off⟩

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {Sh : Shared} {r r1 r2 : RtState}
    {H H1 H2 : BitVec 64 → Prop}
  {d d1 d2 : MachineData} {X : DispPool} {q : BitVec 64}

/-! ## The frame -/

theorem onStk_iff (he : Entry c) : OnStk c q ↔ (rspOf c.m0).toNat - (c.S + 2896) ≤ q.toNat ∧
    q.toNat < (rspOf c.m0).toNat + 8 :=
  below_iff (n := c.S + 2896) (k := 8) he.ok.rsp_toNat.1 he.ok.rsp_toNat.2.1

/-- The frame's numbers. -/
theorem base_nums (he : Entry c) : c.fr.base.toNat = (rspOf c.m0).toNat - 2896 ∧ c.S + 2896 ≤ (rspOf c.m0).toNat ∧
    (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, -, h4⟩ := he.ok.rsp_toNat
  exact ⟨h4, h1, h2⟩

theorem kit_base (he : Entry c) (hS : 8 ≤ c.S) : (c.fr.base - 8#64).toNat = (rspOf c.m0).toNat - 2904 ∧
    (c.fr.base - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - (c.S + 2896) := by
  obtain ⟨h1, h2, h3⟩ := base_nums he
  have := c.fr.base.isLt
  constructor
  · rw [BitVec.toNat_sub, h1]
    show (2 ^ 64 - 8 + _) % _ = _
    omega
  · rw [BitVec.toNat_sub, h1, BitVec.toNat_ofNat]
    omega

/-- **The kit's stack is the call's.** -/
theorem kit_stk (he : Entry c) (hS : 8 ≤ c.S) : eoK.Stk (eoCtx rt c X) q ↔ OnStk c q := by
  obtain ⟨h1, h2, h3⟩ := base_nums he
  rw [onStk_iff he]
  show InRange (c.fr.base - BitVec.ofNat 64 c.S) (c.S - 8 + 2912) q ↔ _
  rw [show c.S - 8 + 2912 = c.S + 2904 by omega, below_iff (by omega) (by omega), h1]
  omega

theorem kit_frame (he : Entry c) (hS : 8 ≤ c.S) : FrameOk eoK (eoCtx rt c X) := by
  obtain ⟨h1, h2, h3⟩ := base_nums he
  obtain ⟨h4, h5⟩ := kit_base he hS
  have ha := he.align
  exact ⟨hS, by show (c.fr.base - BitVec.ofNat 64 c.S).toNat + (c.S - 8) = (c.fr.base - 8#64).toNat; omega,
    by show (c.fr.base - 8#64).toNat + 2912 ≤ _; omega, by decide, by show (c.fr.base - 8#64).toNat % 16 = 0; omega⟩

omit [Kraken.Labels] in
/-- A byte of the function's frame, in the kit's. -/
theorem kit_off (c : Call) (o : Nat) : c.fr.base + BitVec.ofNat 64 o = c.fr.base - 8#64 + BitVec.ofNat 64 (o + 8) := by
  rw [Nat.add_comm o 8, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  show _ = c.fr.base - 8#64 + 8#64
  rw [BitVec.sub_add_cancel]

/-- A frame byte from 48 up is none of the head's writes. -/
theorem frame_hi (he : Entry c) (hS : 8 ≤ c.S) {o : Nat} (h1 : 48 ≤ o) (h2 : o < frameSize + 8) :
    InRange (eoCtx rt c X).base eoK.fsz (c.fr.base + BitVec.ofNat 64 o) ∧ ¬ InRange (eoCtx rt c X).base 16
        (c.fr.base + BitVec.ofNat 64 o) ∧
      (¬ ∃ s ∈ eoK.slots, InRange ((eoCtx rt c X).base + BitVec.ofNat 64 s.1) s.2.1 (c.fr.base + BitVec.ofNat 64 o)) ∧
      ¬ InRange (eoCtx rt c X).lo ((eoCtx rt c X).S - 8) (c.fr.base + BitVec.ofNat 64 o) := by
  obtain ⟨-, h4, h5⟩ := base_nums he
  obtain ⟨h6, h7⟩ := kit_base he hS
  have h2 : o < 2904 := h2
  have e : (c.fr.base + BitVec.ofNat 64 o).toNat = (rspOf c.m0).toNat - 2904 + (o + 8) := by
    rw [kit_off, toNat_add_ofNat _ _ (by omega), h6]
  have key : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 2 ^ 64 → (InRange a n (c.fr.base + BitVec.ofNat 64 o) ↔
      a.toNat ≤ (rspOf c.m0).toNat - 2904 + (o + 8) ∧ (rspOf c.m0).toNat - 2904 + (o + 8) < a.toNat + n) := fun h ↦ by
    rw [Sym.inRange_iff h, e]
  refine ⟨?_, fun h ↦ ?_, fun ⟨s, hs, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · show InRange (c.fr.base - 8#64) 2912 _
    rw [key (by omega)]
    omega
  · have h : InRange (c.fr.base - 8#64) 16 _ := h
    rw [key (by omega)] at h
    omega
  · have hb : s.1 + s.2.1 ≤ 56 := (show ∀ s ∈ eoK.slots, s.1 + s.2.1 ≤ 56 by decide) s hs
    have h : InRange (c.fr.base - 8#64 + BitVec.ofNat 64 s.1) s.2.1 _ := h
    have e1 : (c.fr.base - 8#64 + BitVec.ofNat 64 s.1).toNat = (rspOf c.m0).toNat - 2904 + s.1 := by
      rw [toNat_add_ofNat _ _ (by omega), h6]
    rw [key (by rw [e1]; omega), e1] at h
    omega
  · have h : InRange (c.fr.base - BitVec.ofNat 64 c.S) (c.S - 8) _ := h
    rw [key (by omega)] at h
    omega

/-! ## The runtime -/

theorem headWr_of (he : Entry c) (hS : 8 ≤ c.S) (hit : X.it = tb + addrOf inTaskDtpoffLabel) {G : BitVec 64 → Prop}
    (hG : ∀ q, G q → ∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) (h : SetupW eoK (eoCtx rt c X) G q) :
    HeadWr c tb q := by
  rcases h with h | rfl | h
  · exact .inl ((kit_stk he hS).1 h)
  · refine .inr ⟨.cell (inTaskDtpoffLabel, 1), by decide +kernel, ?_⟩
    show InRange (tb + addrOf inTaskDtpoffLabel) 1 X.it
    rw [hit]
    exact inRange_self Nat.one_pos
  · exact .inr (hG q h)

/-- What the program only reads is off the head's writes. -/
theorem RealAt.fixed (h : RealAt rt c tb off Sh r H d.dmem) {g : BitVec 64 × Nat} (hg : g ∈ proveImage.fixed)
    (hq : InRange g.1 g.2 q) : ¬ HeadWr c tb q := by
  rintro (hx | ⟨o, ho, hx⟩)
  · exact h.img.stk q hx ⟨g, fixed_region hg, hq⟩
  · exact obj_fixed h.img.link (setupObj_in h.img.sub ho) hg hq hx

/-- `TABLE` stays over such a step. -/
theorem RealAt.table (h : RealAt rt c tb off Sh r H d.dmem) (mv : RtMove (HeadWr c tb) (fun _ ↦ False) r d r1 d1)
    (hq : InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q) :
    d1.dmem.get? q = d.dmem.get? q := by
  have hin : Obj.In proveImage (.static (ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes)) :=
    show (ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) ∈ proveImage.statics by decide +kernel
  have hr := h.img.image _ (Obj.region (tb := tb) hin)
  refine (mv.stay (BarFix.mapped hr.1 hq) (hr.2 q hq).1 fun _ hf ↦ hf.elim).2.2.1 ?_
  rintro (hx | ⟨o, ho, hx⟩)
  · exact h.img.stk q hx ⟨_, Obj.region hin, hq⟩
  · exact obj_disjoint h.img.link hin (setupObj_in h.img.sub ho)
      (fun e ↦ (show Obj.static (ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) ∉ setupObjs by
          decide +kernel) (e ▸ ho)) hq hx

/-- `TABLE` is not built before such a step, if it is not after it. -/
theorem RealAt.tableCold (h : RealAt rt c tb off Sh r H d.dmem) (mv : RtMove (HeadWr c tb) (fun _ ↦ False) r d r1 d1)
    (hc : TableCold d1.dmem) : TableCold d.dmem :=
  WordAt.of_agree hc fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (h.table mv (inRange_add (by show 656 + i < 664; omega))).symm

/-- **The same facts after a step** that frees no block and writes only the head's bytes. -/
theorem RealAt.move (h : RealAt rt c tb off Sh r H d.dmem) (mv : RtMove (HeadWr c tb) (fun _ ↦ False) r d r1 d1)
    (hr : RtAt rt r1 d1.dmem) (hs : Sh.At r1 d1.dmem H1)
    (hg : ∀ q, H1 q → H q ∨ Source r d (fun _ ↦ False) q) : RealAt rt c tb off Sh r1 H1 d1.dmem := by
  have noF : ∀ {q : BitVec 64} (b : BitVec 64 × Nat), False → ¬ InRange b.1 b.2 q := fun _ hf ↦ hf.elim
  have img : ∀ g ∈ imageRegions proveImage tb, ∀ q, InRange g.1 g.2 q → (d.dmem.get? q).isSome ∧ ¬ r.own q :=
      fun g hg q hq ↦
    ⟨BarFix.mapped (h.img.image g hg).1 hq, ((h.img.image g hg).2 q hq).1⟩
  have fix : ∀ g ∈ proveImage.fixed, ∀ q, InRange g.1 g.2 q → d1.dmem.get? q = d.dmem.get? q := fun g hg q hq ↦
    (mv.stay (img g (fixed_region hg) q hq).1 (img g (fixed_region hg) q hq).2 noF).2.2.1 (h.fixed hg hq)
  refine ⟨hr, hs, fun q hq ↦ ?_, ⟨h.img.sub, h.img.link, h.img.file.of_same fix, h.img.loader.of_same (m' :=
      { c.m0 with dmem := d1.dmem }) fix,
    fun g hg ↦ ⟨fun i hi ↦ ?_, fun q hq ↦ ⟨?_, fun b hb hin ↦ ?_⟩⟩, h.img.hole.of_kept (m := d) (m' := d1) mv.hole,
        h.img.stk⟩⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.stk q hq
    have hx := mv.stay a1 a2 noF
    refine ⟨hx.1, hx.2.1, fun hy ↦ ?_, a4⟩
    rcases hg q hy with hy | hy | hy | ⟨_, hf, -⟩
    · exact a3 hy
    · exact a2 hy
    · exact isNone_absurd a1 hy
    · exact hf
  · have hx := img g hg _ (inRange_add hi)
    exact (mv.stay hx.1 hx.2 noF).1
  · exact (mv.stay (img g hg q hq).1 (img g hg q hq).2 noF).2.1
  · exact ((h.img.image g hg).2 q hq).2 b ((mv.stay (img g hg q hq).1 (img g hg q hq).2 noF).2.2.2 b hb hin) hin

theorem Entered.refl {V : ExecVocab} (h : RealAt rt c tb off V.Sh r H d.dmem) (hlt : T < 2 ^ 64)
    (ht : TopologyAt T d.dmem) : Entered rt c tb off V r H d r H d T :=
  ⟨hlt, ht, .refl, h, .refl, fun _ ↦ id, fun _ ↦ .inl, fun _ ↦ .inl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl, rfl⟩

/-- Two setups, one after the other. -/
theorem Entered.trans {V : ExecVocab} {T' : Nat} (hla : LiveApart r d.dmem) (h : Entered rt c tb off V r H d r1 H1 d1 T)
    (h' : Entered rt c tb off V r1 H1 d1 r2 H2 d2 T') :
    Entered rt c tb off V r H d r2 H2 d2 T' where
  lt := h'.lt
  topo := h'.topo
  mv := (h.mv.trans h'.mv (fun _ hf ↦ hf.elim) hla fun _ hf ↦ hf.elim).mono fun _ hq ↦ hq.elim id id
  real := h'.real
  names := h.names.trans h'.names h.mv
  up q hq := h'.up q (h.up q hq)
  grow q hq := (h'.grow q hq).elim (h.grow q) fun hx ↦ .inr (h.mv.source (fun _ hf ↦ hf.elim) hx)
  acct b hb := (h'.acct b hb).elim (fun hb ↦ (h.acct b hb).imp_right fun hx q hq ↦ h'.up q (hx q hq)) .inr
  topoS hc q hq := (h'.topoS (not_topoCold h.topo) q hq).trans (h.topoS hc q hq)
  frame o h1 h2 := (h'.frame o h1 h2).trans (h.frame o h1 h2)
  regs := h'.regs.trans h.regs
  df := h'.df.trans h.df

/-! ## The state after the walk -/

omit [Kraken.Labels] in
private theorem regs_kr {P : Reg64 → Prop} (h : ∀ x ∈ eoRs, P x.1) : ∀ x ∈ initKr, P x := fun x hx ↦ by
  have : ∃ y ∈ eoRs, y.1 = x := (show ∀ x ∈ initKr, ∃ y ∈ eoRs, y.1 = x by decide) x hx
  obtain ⟨y, hy, rfl⟩ := this
  exact h y hy

theorem regs_eval {c' : DispCtx} {s : MachineData} (h : ∀ x ∈ eoRs, reg s x.1 = x.2.eval (eoK.headEnv c' d)) :
    ∀ x ∈ initKr, reg s x = reg d x :=
  regs_kr fun x hx ↦ (h x hx).trans (by
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    rw [List.mem_singleton.1 hx]
    rfl)

omit [Kraken.Labels] in
theorem kit_rsp (c : Call) : c.fr.base - 8#64 + 16#64 = c.fr.base + 8#64 := by
  rw [show (16#64 : BitVec 64) = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- After the head's walk alone. -/
theorem HeadS.of_u (he : Entry c) (hS : 8 ≤ c.S) (hit : X.it = tb + addrOf inTaskDtpoffLabel) (hio : ¬ OnStk c X.it)
    {s : MachineData}
    (hrsp : rspOf s = (eoCtx rt c X).base + 16#64) (hdf : s.df = false) (h : KeepU eoK (eoCtx rt c X) d s.dmem)
    (hrg : ∀ x ∈ eoRs, reg s x.1 = x.2.eval (eoK.headEnv (eoCtx rt c X) d)) : HeadS c tb d s where
  rsp := hrsp.trans (kit_rsp c)
  df := hdf
  kept := h.kept
  same q h1 h2 := h.same q fun hx ↦ hx.elim (fun hx ↦ h2 (hx.trans hit)) fun hx ↦
      h1 ((kit_stk (rt := rt) (X := X) he hS).1 ((kit_frame he hS).frame_stk hx))
  it := hit ▸ h.it
  frame o h1 h2 := by
    obtain ⟨a1, a2, a3, a4⟩ := frame_hi (rt := rt) (X := X) he hS h1 h2
    refine h.frame _ (fun hx ↦ ?_) a1
    rcases hx with hx | hx | hx
    · exact hio (hx ▸ (kit_stk (rt := rt) (X := X) he hS).1 ((kit_frame he hS).frame_stk a1))
    · exact a2 hx
    · exact a3 hx
  slot := by
    have := h.slots (24, 8, .it) (by decide)
    rw [kit_off, ← hit]
    exact this
  regs := regs_eval hrg

end

section
variable [Host] {rt : Runtime} {c : Call} {tb cell : BitVec 64} {off T : Nat} {r : RtState} {H : BitVec 64 → Prop}
    {d : MachineData} {X : DispPool}

/-- After the pool's setup. -/
theorem HeadS.of_t (he : Entry c) (hS : 8 ≤ c.S) (hit : X.it = tb + addrOf inTaskDtpoffLabel) (hio : ¬ OnStk c X.it)
    {n k : Nat}
    {st : MachineState} (h : AtPoolT eoK 262 eoRs k (eoCtx rt c X) n d st) (hp : ∀ q, PoolMem X.p X.wp X.T d.dmem q →
    ¬ OnStk c q) : HeadS c tb d st.data where
  rsp := h.rsp.trans (kit_rsp c)
  df := h.df
  kept := h.keep.kept
  same q h1 h2 := by
    by_cases hq : 2 ≤ X.T ∧ PoolMem X.p X.wp X.T d.dmem q
    · exact h.pool q hq.1 hq.2
    refine h.keep.same q fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx
    · exact h2 (hx.trans hit)
    · exact h1 ((kit_stk (rt := rt) (X := X) he hS).1 ((kit_frame he hS).frame_stk hx))
    · exact hq hx
    · exact h1 ((kit_stk (rt := rt) (X := X) he hS).1 ((kit_frame he hS).out_stack hx).1)
  it := hit ▸ h.keep.it
  frame o h1 h2 := by
    obtain ⟨a1, a2, a3, a4⟩ := frame_hi (rt := rt) (X := X) he hS h1 h2
    refine h.keep.frame _ (fun hx ↦ ?_) a1
    rcases hx with hx | hx | hx | hx | hx
    · exact hio (hx ▸ (kit_stk (rt := rt) (X := X) he hS).1 ((kit_frame he hS).frame_stk a1))
    · exact a2 hx
    · exact a3 hx
    · exact hp _ hx.2 ((kit_stk (rt := rt) (X := X) he hS).1 ((kit_frame he hS).frame_stk a1))
    · exact a4 hx
  slot := by
    have := h.keep.slots (24, 8, .it) (by decide)
    rw [kit_off, ← hit]
    exact this
  regs := regs_eval h.regs

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
