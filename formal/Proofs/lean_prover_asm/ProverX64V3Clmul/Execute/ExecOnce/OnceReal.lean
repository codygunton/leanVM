module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceCalls
public import ProverX64V3Clmul.Execute.ExecOnce.PoolFrom
public import ProverX64V3Clmul.Execute.ExecOnce.CallOpen
public import ProverX64V3Clmul.Execute.ExecOnce.ImageAt
public import ProverX64V3Clmul.Hints.DlogUnique
import ProverAsm.Contract.Prove.WarmRestart
import ProverAsm.Heavy

/-!
# The interpreter's precondition at the real runtime (x86-64)

`AtCalls` says the callee's precondition for each real runtime behind the walk's. Here the walk's runtime owns the
shared memory of `execute_once`'s entry (`topoVocab`), so there is one: `TABLE` and the pool's environment are read out
of it.

- `topo_table`: `bounded_dlog`'s `TABLE` in the shared memory;
- `CallShare`: the pool, `TABLE` and the image at the call, and that the callee's objects and blocks are none of them;
- `calls_real`: `SegRunPre` or `WalkMemPre` at the real runtime, with the shared memory that it has there, `CallShare`, and that few of the shared reads are enough (`TightAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdrAt)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem)
open LeanVM.Parameters (E)

@[expose] public section

/-- **What the function may write of the shared memory or get from the runtime** since the entry `m`, where it holds `H`. It is all of the pool at each
later point, also of a pool that the function set up. -/
def EntryWr [Host] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (w0 : DataMem) (σ : RtState) (H : BitVec 64 → Prop)
    (m : MachineData) (F0 : HeapBlock → Prop) (q : BitVec 64) : Prop :=
  HeldMem σ H q ∨ Src0 ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0 q

/-- **A byte that the call `d` of `segments::run` only reads**: its read-only data, the shared reads `R`, the plan's first word. -/
def CallRo [Kraken.Labels] (R : BitVec 64 → Prop) (d : MachineData) (q : BitVec 64) : Prop :=
  InRegions segRunImageRegions q ∨ R q ∨ InRange (reg d .rsi) 8 q

/-- **The shared memory at the call `d` of `segments::run`**, for the shared reads `R`, the callee's blocks `bl` and `TABLE` at `t`: the pool is in the ready state, in memory
that is off the call's stack, none of the callee's objects and blocks, none of `TABLE`'s and of the bytes that it only reads (`CallRo`), and in `G`; the image is there, and
none of the callee's; nor is the plan's first word; the links' table, where empty, has the static group. -/
structure CallShare [Host] (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (G : BitVec 64 → Prop) (S T : Nat) (r : RtState)
    (t : Option GPowHdr) (d : MachineData) (R : BitVec 64 → Prop) (bl : List Region) : Prop where
  pool : ∃ H, ReadySharedAt tb cell off σs ms r d.dmem H ∧
    ∀ q, H q → ¬ scratchRet d (S + segRunFrame) q ∧ ¬ WalkW d bl q ∧ ¬ TableMem t q ∧ ¬ CallRo R d q ∧ G q
  table : ∀ q, TableMem t q → (d.dmem.get? q).isSome ∧ ¬ r.own q ∧ GotApart q 1 ∧ ¬ scratchRet d (S + segRunFrame) q
  here : ImageHere proveImage (S + segRunFrame) r tb off d
  image : ∀ q, InRegions (imageRegions setupImage tb) q → ¬ WalkW d bl q
  topo : TopologyAt T d.dmem
  plan : ∀ q, InRange (reg d .rsi) 8 q → ¬ TableMem t q ∧ ¬ WalkW d bl q
  links : LinksStatic d.dmem (reg d .rdx)
  ro : ∀ q, CallRo R d q → GotApart q 1 ∧ ¬ InRegions (setupImage.writable ++ setupImage.cells tb) q

/-- **At the interpreter's call, the callee's precondition at the real runtime** `rt`, in the state `r`: the frame's
budget split, the pool's environment `topoEnv W` with `T` threads for each write set `W` in `G`: the dispatch's own set is known only here; at
`segments::run`, `D` of the callee's blocks; at `walk::<Mem>`, that few of the shared reads are enough, for an entry with few bytes (`EntryTight`); and the walk's state behind the call, which owns the shared memory `Hq` (`CallBack`). -/
def RealCall [WalkMem.SitesLaw] [Host] (k : Nat) (c : Call) (cp : Compiled) (wit : List (String × List (List E))) (wb : List Region)
    (pr : LeanVM.Semantics.LeanIsaProgram) (v0 v1 : E) (rt : Runtime) (S T : Nat) (G : BitVec 64 → Prop)
    (D : (BitVec 64 → Prop) → List Region → Prop) (seg : Bool)
    (r : RtState) (Hq : BitVec 64 → Prop) (t : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ (d0 : MachineData) (pb bl : List Region), SegIn c d0 st.data ∧ (∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) ∧
    (∃ hk, VecHdrAt c.m0.dmem c.vec hk 0 ∧ CallBack k c hk seg (view r Hq fun _ ↦ False) bl st.data) ∧
    if seg then
      (st.pc = Kraken.label! segRunLabel ∧ retOf st.data = Host.addrOf (k + 1230)) ∧
        (∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit (eoReadsOf c wb pb) rowsHeld) (topoEnv W) rt S r (planNew cp wit).1 pr T
          (seedState cp wit c.mf v0 v1) [] bl t st.data) ∧ D (eoReadsOf c wb pb) bl
    else
      (st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (k + 1250)) ∧
        reg st.data .r9 = c.fr.base + 88#64 ∧
        WalkMemPre (fixedKit (eoReadsOf c wb pb) rowsHeld) rt (S + 2448) r (planNew cp wit).1 pr
          (seedState cp wit c.mf v0 v1) [] .never bl t st.data ∧
        (EntryTight c cp wit → TightAt (eoReadsOf c wb pb) (planNew cp wit).1 pr (planNew cp wit).1.streams st.data)

end

public section

variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {w0 w : DataMem}
  {σ r : RtState} {m m2 : MachineData} {H Hq X W : BitVec 64 → Prop} {F0 : HeapBlock → Prop} {rt : Runtime}

/-- **`TABLE` is in the shared memory.** -/
theorem topo_table {h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0} {d : DataMem}
    (h : (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 X w).Sh.At r d Hq) :
    ∃ t, DlogTableAt r d t ∧ ∀ q, TableMem t q → Hq q := by
  obtain ⟨⟨H1, h1, -, -, h4⟩, -, -⟩ := h
  obtain ⟨⟨Ha, Hb, -, ⟨t, ht, hHb, -⟩, -, hH⟩, -⟩ := h1
  exact ⟨t, ht, fun q hq ↦ h4.held_mono (d := { m with dmem := d }) (.inl ((hH q).mpr (.inr ((hHb q).mpr hq))))⟩

omit [Host] in
/-- A byte of a region that is off the GOT slots is off them. -/
theorem got_byte [Kraken.Labels] {a : BitVec 64} {n : Nat} {q : BitVec 64} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 := fun l hl i hi hx ↦ by
  obtain rfl := BarFix.one hx
  exact h l hl i hi hq

omit [Host] in
private theorem stk_noWrap {r a : Nat} (h1 : a ≤ r) (h2 : r + 8 ≤ 2 ^ 64) : r - a + (a + 8) ≤ 2 ^ 64 := by omega

omit [Host] in
/-- A byte of the function's frame is on its stack. -/
theorem frame_stk [Kraken.Labels] {c : Call} (he : Entry c) {o n : Nat} {q : BitVec 64} (ho : o + n ≤ frameSize + 8)
    (hq : InRange (c.fr.base + BitVec.ofNat 64 o) n q) : scratchRet c.m0 (c.S + frameSize) q := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have h1 : c.S + frameSize ≤ (rspOf c.m0).toNat := h1
  have h2 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := h3
  have h4 : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := h4
  have hf : frameSize = 2896 := rfl
  have hn : 0 < n := Nat.zero_lt_of_lt hq
  have e : (c.fr.base + BitVec.ofNat 64 o).toNat = c.fr.base.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have hw : (c.fr.base + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by omega
  have hs : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat + (c.S + frameSize + 8) ≤ 2 ^ 64 := by
    rw [h3]
    exact stk_noWrap h1 h2
  have hq := (ProverX64V3Clmul.Runtime.inRange_iff hw).1 hq
  refine (ProverX64V3Clmul.Runtime.inRange_iff hs).2 ?_
  omega

omit [Host] in
/-- Two parts of the function's frame that do not meet. -/
theorem frame_two [Kraken.Labels] {c : Call} (_he : Entry c) {o n o' n' : Nat} {q : BitVec 64} (ho : o + n ≤ frameSize + 8)
    (h : o' + n' ≤ o ∨ o + n ≤ o' ∧ o' + n' ≤ frameSize + 8) (hq : InRange (c.fr.base + BitVec.ofNat 64 o) n q)
    (hq' : InRange (c.fr.base + BitVec.ofNat 64 o') n' q) : False := by
  have hf : frameSize = 2896 := rfl
  obtain ⟨i, hi, rfl⟩ := range_exists hq
  obtain ⟨j, hj, e⟩ := range_exists hq'
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
  have e : BitVec.ofNat 64 (o + i) = BitVec.ofNat 64 (o' + j) := by
    have h2 := congrArg (· - c.fr.base) e
    simp only [BitVec.add_comm c.fr.base, BitVec.add_sub_cancel] at h2
    exact h2
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

omit [Host] in
/-- A byte of the stack is in nothing that is apart from it. -/
theorem stk_apart [Kraken.Labels] {c : Call} (he : Entry c) {a : BitVec 64} {n : Nat} {q : BitVec 64}
    (h : Apart (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) a n) (hw : NoWrap a n) (hq : scratchRet c.m0 (c.S + frameSize) q)
    (hx : InRange a n q) : False := by
  obtain ⟨h1, h2, h3, -⟩ := he.ok.rsp_toNat
  have h1 : c.S + frameSize ≤ (rspOf c.m0).toNat := h1
  have h2 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := h3
  have hs : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat + (c.S + frameSize + 8) ≤ 2 ^ 64 := by
    rw [h3]
    exact stk_noWrap h1 h2
  have hq := (ProverX64V3Clmul.Runtime.inRange_iff hs).1 hq
  have hx := (ProverX64V3Clmul.Runtime.inRange_iff (show a.toNat + n ≤ 2 ^ 64 from hw)).1 hx
  unfold Apart at h
  omega

omit [Host] in
/-- **The image's fixed bytes are areas of the entry.** -/
theorem fixed_area [Kraken.Labels] {c : Call} {τ : RtState} (he : Entry c) (hI : ImageHere proveImage (c.S + frameSize) τ tb off c.m0)
    (hfix : ∀ q, InRegions proveImage.fixed q → ¬ c.σ.own q) {g : Region} (hg : g ∈ proveImage.fixed) (h0 : 0 < g.2) : c.fr.Area g.1 g.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have h1 : c.S + frameSize ≤ (rspOf c.m0).toNat := h1
  have h2 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := h3
  have hn : NoWrap g.1 g.2 := hI.link.noWrap (fixed_region hg)
  refine ⟨(hI.image g (fixed_region hg)).1, hn, ?_, fun i hi ↦ hfix _ ⟨g, hg, ProverAsm.Runtime.inRange_add hi⟩⟩
  show Apart (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) (c.S + frameSize + 8) g.1 g.2
  have off : ∀ q, scratchRet c.m0 (c.S + frameSize) q → ¬ InRange g.1 g.2 q := fun q hq hx ↦ hI.stk q hq ⟨g, fixed_region hg, hx⟩
  have hs : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat + (c.S + frameSize + 8) ≤ 2 ^ 64 := by
    rw [h3]
    exact stk_noWrap h1 h2
  have hn' : g.1.toNat + g.2 ≤ 2 ^ 64 := hn
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat g.1.toNat with hab | hab
  · exact off g.1 ((ProverX64V3Clmul.Runtime.inRange_iff hs).2 (by omega)) ((ProverX64V3Clmul.Runtime.inRange_iff hn').2 (by omega))
  · exact off (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)) ((ProverX64V3Clmul.Runtime.inRange_iff hs).2 (by omega))
      ((ProverX64V3Clmul.Runtime.inRange_iff hn').2 (by omega))

/-- `RealCall` for a weaker `D`. -/
theorem RealCall.monoD [WalkMem.SitesLaw] {k : Nat} {c : Call} {cp : Compiled} {wit : List (String × List (List E))} {wb : List Region} {pr : LeanVM.Semantics.LeanIsaProgram} {v0 v1 : E} {S T : Nat}
    {G : BitVec 64 → Prop} {D D' : (BitVec 64 → Prop) → List Region → Prop} {seg : Bool} {t : Option GPowHdr} {st : MachineState}
    (h : RealCall k c cp wit wb pr v0 v1 rt S T G D seg r Hq t st) (hD : ∀ R bl, D R bl → D' R bl) : RealCall k c cp wit wb pr v0 v1 rt S T G D' seg r Hq t st := by
  obtain ⟨d0, pb, bl, h1, h2, h3, h4⟩ := h
  refine ⟨d0, pb, bl, h1, h2, h3, ?_⟩
  cases seg with
  | false => exact h4
  | true => exact ⟨h4.1, h4.2.1, hD _ _ h4.2.2⟩

/-- **The callee's precondition at the real runtime**, and the shared memory there. `hro`: the pool's dispatches write
none of the read-only regions (`W`: any set that holds what the function may write, `hEW`), and these are off the GOT slots; `hlive`: no live block of the entry on the stack; `hI`, `hfix`: the image at the entry `m2`, its fixed bytes none of the walk's runtime; `hvec`: nor of the caller's
`Vec<Lanes>`. -/
theorem calls_real [WalkMem.SitesLaw] {h0 : HistPre ((readyVocab tb cell off σs ms).tabled w0).whole σ H m F0} {S T k : Nat}
    {program : ProverAsm.Model.Shim.Program} {cp : Compiled} {wit : List (String × List (List E))} {wb : List Region}
    {pr : LeanVM.Semantics.LeanIsaProgram} {v0 v1 : E} {seg : Bool} {st : MachineState} (hT : TopologyAt T w)
    (hro : ∀ p, InRegions segRunImageRegions p → ¬ W p ∧ ¬ InRange (addrOf topologyLabel) topoBytes p)
    (hgot : ∀ r ∈ segRunImageRegions, GotApart r.1 r.2)
    (hEW : ∀ q, EntryWr tb cell off σs ms w0 σ H m F0 q → W q)
    (hlive : ∀ b ∈ σ.live, Apart b.1 b.2 (rspOf m2 - BitVec.ofNat 64 (S + segRunFrame + frameSize)) (S + segRunFrame + frameSize + 8))
    (he : Entry (onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w) rt (S + segRunFrame)
      σ (HeldMem σ H) program m2))
    (hI : ImageHere proveImage (S + segRunFrame + frameSize) σ tb off m2)
    (hfix : ∀ q, InRegions proveImage.fixed q → ¬ (view σ (HeldMem σ H) fun _ ↦ False).own q)
    (hvec : ∀ q, InRange (reg m2 .r9) 24 q → ¬ InRegions proveImage.fixed q)
    (h : AtCalls k (onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w) rt (S + segRunFrame)
      σ (HeldMem σ H) program m2) cp wit wb pr v0 v1 seg st) :
    ∃ r t Hq, (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w).Sh.At r st.data.dmem Hq ∧
      RealCall k (onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w) rt (S + segRunFrame)
        σ (HeldMem σ H) program m2) cp wit wb pr v0 v1 rt S T W
        (fun R bl ↦ CallShare tb cell off σs ms (EntryWr tb cell off σs ms w0 σ H m F0) S T r t st.data R bl ∧
          (EntryTight (onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0 (ImgRw tb) w) rt (S + segRunFrame) σ (HeldMem σ H) program m2) cp wit →
            TightAt R (planNew cp wit).1 pr (planNew cp wit).1.streams st.data)) seg r Hq t st := by
  obtain ⟨d0, pb, σ', bl, a1, a2, ⟨⟨B, hrt⟩, hkeep, hsame, hreads, hlinks⟩, a3, a5, ⟨vh, a6, a7⟩, a4⟩ := h
  obtain ⟨r, Hq, t, b1, b2, b3, hv⟩ := rtOpen_call a2 fun _ _ hh ↦ topo_table hh
  have hp : ∀ {W' : BitVec 64 → Prop}, (∀ q, W' q → W q) → PoolIn (topoEnv W') r (S + segRunFrame) T bl st.data := fun hW ↦
    poolIn_of b2 hT b3 a3 fun p hp ↦ ⟨fun hx ↦ (hro p hp).1 (hW p hx), (hro p hp).2⟩
  refine ⟨r, t, Hq, b2, d0, pb, bl, a1, fun b hb ↦ ⟨b1.real.sub b (a5 b hb).1, (a5 b hb).2⟩, ⟨vh, a6, hv ▸ a7⟩, ?_⟩
  cases seg with
  | false => exact ⟨a4.1, a4.2.1, a4.2.2.1 rfl b1 (hp fun _ h ↦ h), a4.2.2.2⟩
  | true =>
    have P := a4.2.1 rfl b1 (hp fun _ h ↦ h)
    refine ⟨a4.1, fun W' hW ↦ a4.2.1 rfl b1 (hp hW), ?_, a4.2.2⟩
    obtain ⟨⟨H1, h1, -, -, h4⟩, hw, hX⟩ := id b2
    obtain ⟨h1', -⟩ := h1
    obtain ⟨Ha, Hb, hr, ⟨t', ht', hHb, hoff⟩, hap, hH⟩ := id h1'
    obtain rfl : t' = t := Hints.dlog_unique ht' b1.table fun _ _ ↦ rfl
    have held : ∀ q, Ha q → HeldMem r H1 q := fun q hq ↦ .inl ((hH q).mpr (.inl hq))
    have hHq : ∀ q, Ha q → Hq q := fun q hq ↦ h4.held_mono (d := { m with dmem := st.data.dmem }) (held q hq)
    have stk : ∀ q, scratchRet st.data (S + segRunFrame) q → ¬ InRegions (imageRegions proveImage tb) q := fun q hq ↦
      hI.stk q (he.ok.scratch_sub a1.rsp hq)
    have here : ImageHere proveImage (S + segRunFrame) r tb off st.data := by
      refine imageHere_at (V' := histVocab ((readyVocab tb cell off σs ms).tabled w0).whole (whole_stable _) σ H m F0 h0)
        (hQ := fun h hd p hp ↦ (h p hp).trans (hd p hp)) hI
        (fun q hq hh ↦ hfix q hq (.inr (.inl (.inl hh)))) (hv ▸ hrt) b2 hkeep (fun q ⟨g, hg, hq⟩ ↦ ?_) stk
      exact hsame (fixed_area he hI hfix hg (Nat.zero_lt_of_lt hq)) q hq
    -- the shared memory is the walk's runtime's, and no byte that the call only reads is
    have own : ∀ q, Hq q → σ'.own q := fun q hq ↦ (b3 q hq).2
    have plan : ∀ q, InRange (reg st.data .rsi) 8 q → ¬ σ'.own q ∧ GotApart q 1 := fun q hq ↦ by
      obtain ⟨-, -, w3, w4⟩ := win_safe he hrt a1.rsp hkeep (o := 600) (n := 8) (by decide) (by decide) (by decide)
      rw [a1.rsi] at hq
      exact ⟨(w4 q hq).1, got_byte w3 hq⟩
    have image : ∀ q, InRegions segRunImageRegions q → ∀ q', HeldMem r H1 q' → q' ≠ q := fun q hq q' hq' e ↦
      (hro q hq).1 (hEW q (e ▸ h4.grow q' hq'))
    have offPool : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬ σ'.own q ∧ GotApart q 1) → ∀ q, Ha q → ¬ CallRo R st.data q := fun hreads q hq hx ↦ by
      rcases hx with hx | hx | hx
      · exact image q hx q (held q hq) rfl
      · exact (hreads q hx).1 (own q (hHq q hq))
      · exact (plan q hx).1 (own q (hHq q hq))
    have ro : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬ σ'.own q ∧ GotApart q 1) →
        ∀ q, CallRo R st.data q → GotApart q 1 ∧ ¬ InRegions (setupImage.writable ++ setupImage.cells tb) q := fun hreads q hx ↦ by
      have up : InRegions (setupImage.writable ++ setupImage.cells tb) q → ImgRw tb q := fun ⟨g, hg, hin⟩ ↦ ⟨g, (List.mem_append.1 hg).elim
        (fun hg ↦ List.mem_append_left _ (setup_sub_prove.writable hg)) (fun hg ↦ by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
          exact List.mem_append_right _ (List.mem_map.2 ⟨l, setup_sub_prove.locals hl, rfl⟩)), hin⟩
      rcases hx with hx | hx | hx
      · obtain ⟨g, hg, hin⟩ := id hx
        exact ⟨got_byte (hgot g hg) hin, fun hw ↦ image q hx q (.inl (image_shared hI.loader.scratch h1' (up hw))) rfl⟩
      · exact ⟨(hreads q hx).2, fun hw ↦ (hreads q hx).1 (own q (hX q (up hw)).1)⟩
      · exact ⟨(plan q hx).2, fun hw ↦ (plan q hx).1 (own q (hX q (up hw)).1)⟩
    refine ⟨⟨Ha, hr, fun q hq ↦ ⟨(b3 q (hHq q hq)).1, fun hx ↦ a3 q hx (b3 q (hHq q hq)).2, fun hx ↦ hap q hq ((hHb q).mpr hx),
      offPool hreads q hq, h4.grow q (held q hq)⟩⟩, fun q hq ↦
      have ho := hoff q ((hHb q).mpr hq)
      ⟨ho.1, ho.2.1, ho.2.2, b1.stack q hq⟩, here, fun q hq hx ↦ ?_, topoIs_at hw hT, fun q hq ↦ ?_, hlinks, ro hreads⟩
    rotate_left
    · -- the plan's first word is in the function's frame, which is none of the runtime's and in no block
      have hq : InRange (reg st.data .rsi) 8 q := hq
      rw [a1.rsi] at hq
      have hs := frame_stk he (o := 600) (n := 8) (by decide) hq
      have own : ¬ σ'.own q := fun ho ↦ he.ok.not_scratchRet_of_heapish (hrt.own q ho) hs
      refine ⟨fun hx ↦ own (b3 q (h4.held_mono (d := { m with dmem := st.data.dmem }) (.inl ((hH q).mpr (.inr ((hHb q).mpr hx)))))).2, ?_⟩
      rintro ⟨o, ho, hx⟩
      rcases List.mem_append.1 ho with ho | ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        have obj : ∀ {o n : Nat}, o + n ≤ 600 ∨ 608 ≤ o ∧ o + n ≤ frameSize + 8 → InRange ((onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0
            h0 (ImgRw tb) w) rt (S + segRunFrame) σ (HeldMem σ H) program m2).fr.base + BitVec.ofNat 64 o) n q → False := fun h1 h2 ↦
          frame_two he (o := 600) (n := 8) (by decide) h1 hq h2
        rcases ho with rfl | rfl | rfl | rfl
        · have hx : InRange (reg st.data .rdi) 104 q := hx
          rw [a1.rdi] at hx
          exact obj (o := 216) (.inl (by decide)) hx
        · have hx : InRange (reg st.data .rdx) 768 q := hx
          rw [a1.rdx] at hx
          exact obj (o := 1496) (.inr (by decide)) hx
        · have hx : InRange (reg st.data .rcx) 288 q := hx
          rw [a1.rcx] at hx
          exact obj (o := 808) (.inr (by decide)) hx
        · have hx : InRange (reg st.data .r8) 24 q := hx
          rw [a1.r8] at hx
          exact stk_apart he he.vec.2.2.1 he.vec.2.1 hs hx
      · have hl : o ∈ r.live := (P.live o ho).1
        by_cases hm : Meets Hq o
        · refine own ?_
          rw [hv]
          exact .inr (.inl (.inr ⟨o, hl, hm, hx⟩))
        · have hvl : o ∈ σ'.live := by
            rw [hv]
            exact mem_view.2 ⟨hl, hm⟩
          rcases (hrt.live o).1 hvl with hb | hb
          · obtain ⟨i, hi, rfl⟩ := range_exists hx
            exact he.ok.not_scratchRet_of_heapish (SegRun.Fr.heapish_handed (hrt.handed o hb) i hi) hs
          · exact stk_apart he (Apart.symm' (hlive o (mem_view.1 hb).1)) (b1.pre.2.2.1.2.2 o hl).2.1 hs hx
    obtain ⟨g, hg, hin⟩ := hq
    have writable : InRegions (proveImage.writable ++ proveImage.cells tb) q → False := fun hq ↦ a3 q hx (b3 q (hX q hq).1).2
    rcases List.mem_append.1 hg with hg | hg
    · rcases List.mem_append.1 hg with hg | hg
      · have hg := setup_sub_prove.fixed hg
        have fr : ∀ {o n : Nat}, o + n ≤ frameSize + 8 → InRange ((onceCall (topoVocab ((readyVocab tb cell off σs ms).tabled w0) σ H m F0 h0
            (ImgRw tb) w) rt (S + segRunFrame) σ (HeldMem σ H) program m2).fr.base + BitVec.ofNat 64 o) n q → False := fun ho hq ↦
          hI.stk q (frame_stk he ho hq) ⟨g, fixed_region hg, hin⟩
        obtain ⟨o, ho, hq⟩ := hx
        rcases List.mem_append.1 ho with ho | ho
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl
          · have hq : InRange (reg st.data .rdi) 104 q := hq
            rw [a1.rdi] at hq
            exact fr (o := 216) (by decide) hq
          · have hq : InRange (reg st.data .rdx) 768 q := hq
            rw [a1.rdx] at hq
            exact fr (o := 1496) (by decide) hq
          · have hq : InRange (reg st.data .rcx) 288 q := hq
            rw [a1.rcx] at hq
            exact fr (o := 808) (by decide) hq
          · have hq : InRange (reg st.data .r8) 24 q := hq
            rw [a1.r8] at hq
            exact hvec q hq ⟨g, hg, hin⟩
        · exact ((here.image g (fixed_region hg)).2 q hin).2 o (P.live o ho).1 hq
      · exact writable ⟨g, List.mem_append_left _ (setup_sub_prove.writable hg), hin⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact writable ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨l, setup_sub_prove.locals hl, rfl⟩), hin⟩

#guard_axioms topo_table
#guard_axioms calls_real

end

end ProverX64V3Clmul.Execute.ExecOnce
