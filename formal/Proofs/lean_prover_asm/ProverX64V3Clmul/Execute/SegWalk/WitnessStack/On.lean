module

public import ProverX64V3Clmul.Execute.SegWalk.AllocKit.Lift
public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.PopRun
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Setup

/-!
# The witness hints under a run (x86-64)

`WOn ρ k c rd sp`: a witness hint's context `c` under the run `ρ` (`On`): the run may also read the shared reads `rd` (the streams' entries and names), the
popped stream's 40 bytes are in a live block (`WOn.stream_has`: the run's while the loop runs), and the program's sites are off these (`sitesOff`: the pop writes the stream's cursor, and `ExecError::new` reads the sites
later). `WOn.cut3`, `WOn.cut4`: the certificates of the cuts before the loop; `WOn.at`: the context after the pop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Run)

@[expose] public section

/-- **A witness hint's context under the run `ρ`** (see the module's docstring). -/
structure WOn [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (rd : BitVec 64 → Prop) (sp : BitVec 64) : Prop extends On ρ k c where
  shared : Reads ρ rd
  /-- The popped stream's name is short, if the run needs it. -/
  name : AnyStop ρ ∨ NameFew c.m0.dmem (blk sp c.sid)
  /-- The popped stream lies in a live block of the loop, none of the segment's. -/
  stream : ∃ b ∈ c.σ.live, b ∉ c.h.blocks ∧ ∀ q, InRange (blk sp c.sid) 40 q → InRange b.1 b.2 q
  sitesOff : ∃ P, SitesFoot c P ∧ ∀ p, P p → ¬ InRange (blk sp c.sid) 40 p

end

public section

/-- A callee's stack within a larger one. -/
theorem scratchRet_mono {m : MachineData} {S S' : Nat} (h : S ≤ S') (hr : S' ≤ (rspOf m).toNat) (ht : (rspOf m).toNat + 8 ≤ 2 ^ 64) {q : BitVec 64}
    (hq : scratchRet m S q) : scratchRet m S' q := by
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) ht] at hq
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hr ht]
  omega

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {sp : BitVec 64} {g : Nat → BitVec 64} {B : Cut2}

/-- A cut before the pop: the frame, the segment, the hint. -/
theorem WOn.cut3 (h : WOn ρ k c rd sp) (hg : GhR c sp g) (hrs : B.rs = rsH3 ++ []) (hro : B.ro = [2]) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_regs (regions_gh3 (k := 0) (d := c.m0) hrs hg) (by
    rw [hro]
    exact ⟨(h.toOn.frameR d).reg, (h.toOn.segR d).reg, (h.toOn.hintN (n := 16) (by decide)).reg (by decide), trivial⟩)

/-- A cut from the pop's return on: also the popped stream. -/
theorem WOn.cut4 (h : WOn ρ k c rd sp) (hg : GhR c sp g) (hrs : B.rs = rsH) (hro : B.ro = [2]) {d : DataMem}
    (hs : Has ρ d (blk sp c.sid) 40) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  cut_regs (regions_gh (k := 0) (d := c.m0) hrs hg) (by
    rw [hro]
    exact ⟨(h.toOn.frameR d).reg, (h.toOn.segR d).reg, (h.toOn.hintN (n := 16) (by decide)).reg (by decide), hs.reg, trivial⟩)

/-- **The popped stream's bytes are live** where the loop's blocks still are. -/
theorem WOn.stream_live (h : WOn ρ k c rd sp) {σ1 : RtState} (hl : ∀ b ∈ c.σ.live, b ∉ c.h.blocks → b ∈ σ1.live) {q : BitVec 64}
    (hq : InRange (blk sp c.sid) 40 q) : InWords σ1.live q :=
  have ⟨b, hb, hn, hin⟩ := h.stream
  ⟨b, hl b hb hn, hin q hq⟩

/-- **The popped stream is the run's** at a memory `d` after a run that keeps the loop's blocks: none of it is frozen, as it is neither the g-power table's nor in
`TABLE`, whose new blocks were not mapped or the segment's. -/
theorem WOn.stream_has (h : WOn ρ k c rd sp) {r : Run} {es : Nat → BitVec 64 × Nat} (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size)
    {σ1 : RtState} {tb1 : Option GPowHdr} {d : DataMem} (hinv : c.rt.Inv σ1 d) (hla : LiveApart σ1 d) (hT : DlogTableAt σ1 d tb1)
    (hl : ∀ b ∈ c.σ.live, b ∉ c.h.blocks → b ∈ σ1.live) (ht : TableStep c.tb tb1) {S : Nat} {G : BitVec 64 → Prop} {m1 : MachineData}
    (hG : ∀ q, G q → InRegions c.h.blocks q) (hh : ∀ b ∈ tableNew c.tb tb1, Handed S c.σ σ1 G c.m0 m1 b.1 b.2) : Has ρ d (blk sp c.sid) 40 := fun i hi ↦ by
  have hB := H.block hsid
  obtain ⟨hm, ho, hseg, htb, -⟩ := hB.keep H.toHFrame i hi
  have hq : InRange (blk sp c.sid) 40 (blk sp c.sid + BitVec.ofNat 64 i) := inRange_at _ hi
  refine (h.ok.live σ1 d (h.hin.rt ▸ hinv) hla _ (h.stream_live hl hq)).imp_right fun hw ↦ hw fun hf ↦ ?_
  rcases h.hin.frozen σ1 d d tb1 hT (fun _ _ ↦ rfl) _ hf with (hf | ⟨x, hx, hf⟩) | ⟨x, hx, hf⟩
  · exact htb (.inl hf)
  · cases htb' : c.tb with
    | some y =>
      rw [ht (by rw [htb']; rfl), htb'] at hx
      exact htb (.inr ⟨x, by rw [htb', hx], hf⟩)
    | none =>
      obtain ⟨b, hb, hpb⟩ := hf
      have hnew : b ∈ tableNew c.tb tb1 := by rw [htb', hx]; exact hb
      rcases (handed_byte (hh b hnew) hpb).1 with h | h | h
      · exact ho h
      · exact absurd hm (by simpa using h)
      · exact hseg (segW_of_blocks (hG _ h))
  · have hx' : x ∈ c.regs := by simp [HCtx.regs, segRegions, hx]
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hB.noWrap (H.on.held.disj.1 x hx') (hB.seg x hx') hq hf

/-- `stream_has` after a step of the segment's machine. -/
theorem WOn.has_step (h : WOn ρ k c rd sp) {r : Run} {es : Nat → BitVec 64 × Nat} (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size)
    {S : Nat} {W : BitVec 64 → Prop} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {m1 : MachineData}
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ1 h1 s1 tb1 c.m0 m1) {d : DataMem} (hinv : c.rt.Inv σ1 d) (hla : LiveApart σ1 d)
    (hT : DlogTableAt σ1 d tb1) : Has ρ d (blk sp c.sid) 40 :=
  h.stream_has H hsid hinv hla hT (fun b hb hn ↦ (hs.live b).2 (.inl ⟨hb, hn⟩)) hs.table (fun _ h ↦ h) hs.tableHanded

/-- **The program's sites at a later machine of the handler**, a step from its entry that writes none of them. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SitesFoot.at (H : HFrame c) {P : BitVec 64 → Prop} (hP : SitesFoot c P) {W : BitVec 64 → Prop} (hW : ∀ p, P p → ¬ W p)
    {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {m1 : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ1 h1 s1 tb1 c.m0 m1) (hr : rspOf m1 = c.R)
    (hown : s1.seg.own = c.s.seg.own) : SitesFoot (c.at σ1 h1 s1 tb1 m1) P := by
  have hkeep : ∀ p, P p → m1.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦ hP.step hW hs hp
  have hfr := fun p (hp : P p) ↦ hs.fresh_entry hown (hP.mapped p hp) (hP.notOwned p hp) (hP.seg p hp) (hP.table p hp)
  refine ⟨fun d hd ↦ hP.sites d fun p hp ↦ (hd p hp).trans (hkeep p hp), fun d hd q hq ↦ hP.foot d (fun p hp ↦ (hd p hp).trans (hkeep p hp)) q hq,
    fun p hp ↦ ?_, fun p hp ↦ (hfr p hp).1, fun p hp ↦ (hfr p hp).2.1, fun p hp ↦ (hfr p hp).2.2, fun p hp ↦ ?_⟩
  · show (m1.dmem.get? p).isSome
    rw [hkeep p hp]; exact hP.mapped p hp
  · rw [W_at (c := c) (hr.trans H.rsp.symm)]; exact hP.w p hp

/-- **The handler at a later machine**, a step from its entry that may also write bytes off the program's sites, with room in its lists. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.On.atW (h : On ρ k c) {P : BitVec 64 → Prop} (hP : SitesFoot c P) {W : BitVec 64 → Prop} (hW : ∀ p, P p → ¬ W p) {S : Nat}
    {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m) (hr : SegMem.SameRanges c.s s')
    (hroom : Room ρ s' 1 1) : On ρ k (c.at σ' h' s' tb' m) where
  code := h.code
  ok := h.ok
  full := h.full
  hint := h.hint
  hin := h.hin.next rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.g hr.1 hr.reads hs.empty (fun d hd q hq ↦
    sitesFoot_of_agree (fun q hq ↦ by
      have hp := hP.foot _ (fun _ _ ↦ rfl) q hq
      exact (hd q fun hin ↦ hP.w q hp (.inr hin)).trans (hP.step hW hs hp)) hq) hroom

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
