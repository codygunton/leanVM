module

public import ProverAsm.Prove.Exec.G3.Cuts
public import ProverAsm.Prove.Exec.G0.Tail
public import ProverAsm.Prove.Exec.Callees
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public import ProverAsm.Keccak.X64.ScalarCut
public import ProverAsm.Transcript.X64Tier.AddRoot.Entry

/-!
# `add_root` in `cpu::prove_execution`: the run (B2.7, piece G3)

`g3_run`: from the commit fragment's stop (`c3673`) with `G3In`, the call `ProverState::add_root(960(%rsp),
2688(%rsp))` reaches the OOD fragment's start (`c3677`) with `G3Out`, or an allocation failure.

`G3In` holds the `ProverState` at `psA m0` (frame slot `960(%rsp)`) with the runtime at `σ1`, the root's 32 bytes at
`rootA m0` (`2688(%rsp)`), the round constants, and what `add_root`'s precondition asks of them with its stack below
the frame's base (`callStack`); its blocks are the runtime's at the entry, unmapped then, or of `fr`. `G3Out` holds
the state after the root (`rootObserved`, the proof grown by the root's bytes), the runtime at some `σ2` that swapped
the proof's block (`LiveSwap`), and the same facts for the next call. The facts `R` ride along: they hold after the
call when they read no byte `add_root` or the walk may write (`G3Wr`).
-/

namespace ProverAsm.Prove.Exec.G3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept)
open ProverAsm.Prove.Exec.G0 (Hyp)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- The `ProverState` at `960(%rsp)`. -/
def psA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 968

/-- The root at `2688(%rsp)`. -/
def rootA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 2696

/-- A callee's stack of `n` bytes below the frame's base, and its return address. -/
def callStack (m0 : MachineData) (n : Nat) : Region := (base m0 - BitVec.ofNat 64 n, n + 8)

/-- **What G3 may write**: the return slot, the `ProverState`, its proof's block `h`, the runtime's memory at `σ1`,
what was not data memory at the entry, `add_root`'s stack. -/
def G3Wr (Sa : Nat) (σ1 : RtState) (m0 : MachineData) (h : PsHeap) (a : BitVec 64) : Prop :=
  InRange (base m0) 8 a ∨ InRange (psA m0) psSize a ∨ InRegions (h.proof.block 1) a ∨ σ1.own a ∨ Unm m0 a ∨
    InRange (base m0 - BitVec.ofNat 64 (addRootStack Sa)) (addRootStack Sa) a

/-- **G3's facts at the commit fragment's stop**: DF clear, the hole left alone, the facts `R`; the runtime at `σ1`;
the `ProverState` holding `sponge`, `proof`, `openings` in the blocks `h`, the root, the round constants, no grind's
challenge waiting; `add_root`'s stack, the constants, the root, the state and its blocks apart, the state, the
constants and the root not the runtime's, the state off its GOT slots; the state's blocks the runtime's at the entry,
unmapped then, or of `fr`. -/
def G3In (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (Sa : Nat)
    (R : DataMem → Prop) (σ1 : RtState) (h : PsHeap) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (root : Digest256) : (Nat → BitVec 64) → MachineData → Prop := fun _ d ↦
  d.df = false ∧ HoleKept m0 d ∧ R d.dmem ∧ RtAt rt σ0 m0 fr σ1 d ∧
    ProverStateAt σ1 d.dmem (psA m0) sponge proof openings h ∧ BytesAt d.dmem (rootA m0) (digestBytes root) ∧
    RcAt d.dmem ∧ sponge.ground = none ∧
    Disjoint (callStack m0 (addRootStack Sa) :: [(TranscriptTier.rcAddr, rcSize), (rootA m0, digestSize)] ++
      (psA m0, psSize) :: h.blocks) ∧
    NotOwned σ1 ((psA m0, psSize) :: [(TranscriptTier.rcAddr, rcSize), (rootA m0, digestSize)]) ∧ GotApart (psA m0) psSize ∧
    ∀ p, InRegions h.blocks p → σ0.own p ∨ Unm m0 p ∨ Commit.X64.InRegions fr p

/-- **G3's facts at the OOD fragment's start**: DF clear, the hole left alone, the facts `R`; the runtime at some
`σ2` that took the proof's old block back and handed out its new one `pv`, owning only what `σ1` owned, what was
unmapped or the old block; the `ProverState` after the root, its blocks apart from `add_root`'s stack, not the
runtime's, and the runtime's at the entry, unmapped then, or of `fr`. -/
def G3Out (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : List (BitVec 64 × Nat)) (Sa : Nat)
    (R : DataMem → Prop) (σ1 : RtState) (h : PsHeap) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (root : Digest256) : (Nat → BitVec 64) → MachineData → Prop := fun _ d ↦
  d.df = false ∧ HoleKept m0 d ∧ R d.dmem ∧ ∃ σ2 pv, RtAt rt σ0 m0 fr σ2 d ∧
    LiveSwap σ1 σ2 (h.proof.block 1) (pv.block 1) ∧
    ProverStateAt σ2 d.dmem (psA m0) (rootObserved sponge root) (proof ++ digestBytes root) openings
      { h with proof := pv } ∧
    NotOwned σ2 [(psA m0, psSize)] ∧
    Disjoint (callStack m0 (addRootStack Sa) :: (psA m0, psSize) :: { h with proof := pv }.blocks) ∧
    (∀ p, σ2.own p → σ1.own p ∨ Unm m0 p ∨ InRegions (h.proof.block 1) p) ∧
    ∀ p, InRegions { h with proof := pv }.blocks p → σ0.own p ∨ Unm m0 p ∨ Commit.X64.InRegions fr p

/-! ## Lemmas -/

/-- A `ProverState`'s blocks are live. -/
theorem ps_live {σ : RtState} {d : DataMem} {a : BitVec 64} {s : Sponge} {proof : List UInt8}
    {O : List (List UInt8)} {h : PsHeap} (hps : ProverStateAt σ d a s proof O h) : ∀ b ∈ h.blocks, b ∈ σ.live := by
  intro b hb
  obtain ⟨-, hpf, -, hob, hlen, hsl, -⟩ := hps
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hpf.2.1 b hb).1
    · exact (hob b hb).1
  obtain ⟨v, hv, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ((hsl i (hlen ▸ hi) hi).2.1 b hb).1

omit [Kraken.Labels] in
/-- A byte in a range is the range's base plus an offset below its size. -/
theorem eq_add_of_inRange {b a : BitVec 64} {n : Nat} (h : InRange b n a) : ∃ i < n, a = b + BitVec.ofNat 64 i :=
  ⟨(a - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

/-- **The return slot is apart from what is apart from a callee's stack**: a byte of the first 8 above the frame's
base is in no region that `Disjoint` puts apart from `callStack m0 n`. -/
theorem slot_off {m0 : MachineData} {n : Nat} (hb : n ≤ (base m0).toNat) (hlt : (base m0).toNat + 8 ≤ 2 ^ 64)
    {L : List Region} (hd : Disjoint (callStack m0 n :: L)) {q : Region} (hq : q ∈ L) {i : Nat} (hi : i < 8) :
    ¬InRange q.1 q.2 (base m0 + BitVec.ofNat 64 i) := by
  have hap : Apart (base m0 - BitVec.ofNat 64 n) (n + 8) q.1 q.2 := (List.pairwise_cons.mp hd.2).1 q hq
  have hnw : NoWrap q.1 q.2 := hd.1 q (List.mem_cons_of_mem _ hq)
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub hb] at hap
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

end

/-! ## The run -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc Sa : Nat} {σ0 σ1 : RtState} {m0 : MachineData}
  {fr : List (BitVec 64 × Nat)} {R : DataMem → Prop} {ph : PsHeap} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {root : Digest256}

/-- The regions of G3's cut at the commit fragment's stop: the frame. -/
theorem regions3673 {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize O H c3673 P g st) :
    (c3673.envAt k g st.data).regions = [(base m0, frameSize + 8)] := by
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, frameSize + 8)] = _
  rw [h17]

/-- **`add_root` from the commit fragment's stop to the OOD fragment's start** (G3), or an allocation failure. -/
theorem g3_run (hp : Placed code k) (h : Hyp rt S Sc σ0 m0 fr) (hadd : AddRootSpecH rt Sa)
    (hSa : addRootStack Sa + frameSize ≤ S) (h16 : (rspOf m0).toNat % 16 = 8)
    (hR : ∀ d d', R d → (∀ a, ¬G3Wr Sa σ1 m0 ph a → d'.get? a = d.get? a) → R d')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0 fr) NoH c3673
      (G3In rt σ0 m0 fr Sa R σ1 ph sponge proof openings root) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', At2 k m0 frameSize (Out σ0 S m0 fr) NoH c3677
      (G3Out rt σ0 m0 fr Sa R σ1 ph sponge proof openings root) g' st2) ∨ AtAllocFailure st2) st := by
  obtain ⟨hdf, hhole, hRd, hrt, hps, hroot, hrc, hgr, hdisj, hno, hgot, hblk⟩ := hA.p
  have hfs : frameSize = 2944 := rfl
  have hpss : psSize = 288 := rfl
  have hds : digestSize = 32 := rfl
  have hrcs : rcSize = 192 := rfl
  have he : (c3673.envAt k g st.data).regions = [(base m0, frameSize + 8)] := regions3673 hA
  have he0 : (c3673.envAt k g st.data).regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id h.rt
  have hb := base_toNat (m0 := m0) (by have := h.hS0; omega)
  have hn : addRootStack Sa ≤ (base m0).toNat := by omega
  have hb8 : (base m0).toNat + 8 ≤ 2 ^ 64 := by omega
  have hfent : ∀ i < frameSize + 8, Ent σ0 S m0 fr (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame h.rt h.hS0 h.frStack hi
  refine At2.walk hp hA (jt := jt) (cuts := cuts) w3673 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hrdi, hrsi, hrsp, hok⟩ := w3673_ok
  -- the walk writes the return slot only
  have hslot : ∀ a, InLim (c3673.envAt k g st.data) [(0, 0, 8)] a → ∃ i < 8, a = base m0 + BitVec.ofNat 64 i := by
    rintro a ⟨q, hq, b, sz, hbq, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    dsimp only at hbq h1 h2
    rw [he0, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact addr_of_range (by omega) h2
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso1 := hm.sameOutside_within hA.wf (ProverAsm.Bus.X64.LayoutTables.callOk2_within hok)
  have hrsp1 : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show (c3673.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq he0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = psA m0 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 968) hrdi]
    show (c3673.envAt k g st.data).base 0 + BitVec.ofInt 64 968 = _
    rw [Env.base_eq he0]
    rfl
  have hrsi1 : reg st1.data .rsi = rootA m0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 2696) hrsi]
    show (c3673.envAt k g st.data).base 0 + BitVec.ofInt 64 2696 = _
    rw [Env.base_eq he0]
    rfl
  -- the regions apart from the callee's stack miss the return slot
  have hoff : ∀ q ∈ [(TranscriptTier.rcAddr, rcSize), (rootA m0, digestSize)] ++ (psA m0, psSize) :: ph.blocks,
      ∀ i < 8, ¬InRange q.1 q.2 (base m0 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ slot_off hn hb8 hdisj hq hi
  have hlimX : ∀ a, InLim (c3673.envAt k g st.data) [(0, 0, 8)] a →
      ∀ q ∈ [(TranscriptTier.rcAddr, rcSize), (rootA m0, digestSize)] ++ (psA m0, psSize) :: ph.blocks, ¬InRange q.1 q.2 a := by
    intro a ha q hq
    obtain ⟨i, hi, rfl⟩ := hslot a ha
    exact hoff q hq i hi
  have hrt1 : RtAt rt σ0 m0 fr σ1 st1.data := hrt.frame hso1 hk1
    (fun a ha hf ↦ by obtain ⟨i, hi, rfl⟩ := hslot a ha; exact not_ent hf (hfent i (by omega)))
    (fun l hl i hi ha ↦ by
      obtain ⟨j, hj, he'⟩ := hslot _ ha
      exact h.rt.2.2.2.2.2 l hl i hi (he' ▸ scratchRet_frame h.rt h.hS0 (by omega)))
  have hps1 : ProverStateAt σ1 st1.data.dmem (psA m0) sponge proof openings ph :=
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep hps hk1 hso1
      (fun p hp ↦ ⟨hlimX p hp (psA m0, psSize) (List.mem_append_right _ (List.mem_cons_self ..)),
        fun ⟨b, hb', hin⟩ ↦ hlimX p hp b (List.mem_append_right _ (List.mem_cons_of_mem _ hb')) hin⟩)
      (ps_live hps)
  have hkeepB : ∀ (a : BitVec 64) (bs : List UInt8), BytesAt st.data.dmem a bs →
      (∀ i < bs.length, ∀ p, InLim (c3673.envAt k g st.data) [(0, 0, 8)] p → p ≠ a + BitVec.ofNat 64 i) →
      BytesAt st1.data.dmem a bs := fun a bs hbs hne i hi ↦ by
    rw [hso1 (a + BitVec.ofNat 64 i) fun hp ↦ hne i hi _ hp rfl]
    exact hbs i hi
  have hnw : ∀ q ∈ [(TranscriptTier.rcAddr, rcSize), (rootA m0, digestSize)] ++ (psA m0, psSize) :: ph.blocks, NoWrap q.1 q.2 :=
    fun q hq ↦ hdisj.1 q (List.mem_cons_of_mem _ hq)
  have hroot1 : BytesAt st1.data.dmem (rootA m0) (digestBytes root) := hkeepB _ _ hroot fun i hi p hp he' ↦
    hlimX p hp (rootA m0, digestSize) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (he' ▸ inRange_add (by
        have := ProverAsm.Transcript.X64Tier.AddRoot.length_digestBytes root
        show i < 32
        omega))
  have hrc1 : RcAt st1.data.dmem := hkeepB _ _ hrc fun i hi p hp he' ↦
    hlimX p hp (TranscriptTier.rcAddr, rcSize) (List.mem_append_left _ (List.mem_cons_self ..))
      (he' ▸ inRange_add (by
        have := ProverAsm.Keccak.X64.Scalar.rcBytes_length
        show i < 192
        omega))
  -- `add_root`'s precondition
  have hPc : AddRootPre rt Sa σ1 sponge proof openings ph root st1.data := by
    dsimp only [AddRootPre, PsCallPre]
    rw [hrdi1, hrsi1]
    refine ⟨⟨hm.df.trans hdf, ?_, rtpre_callee h.rt hSa h.frStack hrsp1 hk01 hrt1, hps1, ?_, hno, hgot⟩,
      hrc1, hgr, hroot1⟩
    · rw [hrsp1, hb]
      have : frameSize = 2944 := rfl
      omega
    · unfold stackRegion
      rw [hrsp1]
      exact hdisj
  -- the callee's footprint
  let n := addRootStack Sa
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data n a ∨ InRegions (ph.proof.block 1) a ∨
    (st1.data.dmem.get? a).isNone
  have hblkOut : ∀ p, InRegions ph.blocks p → Out σ0 S m0 fr p ∨ Unm m0 p := fun p hp ↦ by
    rcases hblk p hp with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inr h'
    · exact .inl (.inr (.inr h'))
  have hproofB : ∀ p, InRegions (ph.proof.block 1) p → InRegions ph.blocks p :=
    fun p ⟨b, hb', hin⟩ ↦ ⟨b, List.mem_append_left _ (List.mem_append_left _ hb'), hin⟩
  have hRc : ∀ a, Rc a → Out σ0 S m0 fr a ∨ Unm m0 a := fun a h' ↦ by
    rcases h' with h' | h' | h' | h'
    · rcases hrt1.2.2.2 a h' with h'' | h'' | h''
      · exact .inl (.inl h'')
      · exact .inr h''
      · exact .inl (.inr (.inr h''))
    · exact .inl (scratch_out h.rt hSa hrsp1 h')
    · exact hblkOut a (hproofB a h')
    · exact .inr (unm_of_kept hk01 h')
  have hnotRc : ∀ (r : Nat) (b : BitVec 64) (nn : Nat), (c3673.envAt k g st.data).regions[r]? = some (b, nn) →
      ∀ i < nn, ¬Rc (b + BitVec.ofNat 64 i) := fun r b nn hr i hi hrc' ↦ by
    rw [he] at hr
    obtain ⟨rfl, rfl⟩ : b = base m0 ∧ nn = frameSize + 8 := by
      rcases r with _ | r
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
        exact ⟨hr.1.symm, hr.2.symm⟩
      · simp at hr
    have he' := hfent i hi
    rcases hRc _ hrc' with h' | h'
    · exact he'.2 h'
    · exact not_ent (.inr (.inl h')) he'
  have hpsLim : ∀ a, InRange (psA m0) psSize a → InLim (c3673.envAt k g st.data) [(0, 968, 1256)] a := by
    intro a ha
    have hS := h.hS0
    have hpsN : (psA m0).toNat = (base m0).toNat + 968 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [hpsN]; omega), hpsN] at ha
    exact ⟨_, List.mem_singleton_self _, base m0, frameSize + 8, he0, by dsimp only; omega,
      by dsimp only; omega⟩
  refine Eventually.mono (At2.callS (l := addRootSym)
    (Qc := fun m m' ↦ AddRootPost rt Sa σ1 sponge proof openings ph root m m' ∧ HoleKept m m') hA hm hpc
    (hadd σ1 sponge proof openings ph root) hPc rfl
    (B := c3677) (H' := NoH) (P' := G3Out rt σ0 m0 fr Sa R σ1 ph sponge proof openings root)
    (Stp := AtAllocFailure) (σ := []) (res := []) (resM := []) (p := 1) (lim := [(0, 0, 8)])
    (clim := [(0, 968, 1256)]) (cp := []) (Rc := Rc) hok ?_) fun st2 h' ↦ h'.imp (fun h'' ↦ ⟨_, h''⟩) id
  rintro st2 ⟨⟨σ', pv, hrp, hps2, hlsw, hmov, hno2, hdis2, hdf2⟩, hhk⟩
  rw [hrdi1] at hrp hps2 hno2 hdis2
  unfold stackRegion at hdis2
  rw [hrsp1] at hdis2
  have hcov := c3673_cov
  refine ⟨⟨hrp.2.2.2.1.mono fun a h' ↦ ?_, hRc, hnotRc, hrp.1.2, hrp.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide),
    (fun q hq ↦ by rw [show c3677.aliases = [] from rfl] at hq; cases hq),
    (fun q hq ↦ by rw [show c3677.bounds = [] from rfl] at hq; cases hq),
    fun a h' ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov (h'.elim id False.elim)), ?_⟩
  · rcases h' with h' | h' | h' | h'
    · exact .inr (.inl (.inl h'))
    · exact .inr (.inl (.inr (.inl h')))
    · rcases h' with h' | h' | h'
      · exact .inl (hpsLim a h')
      · exact .inr (.inl (.inr (.inr (.inl h'))))
      · exact h'.elim
    · exact .inr (.inl (.inr (.inr (.inr h'))))
  -- `G3Out` after the call
  have hso2 := hrp.2.2.2.1
  have hWr1 : ∀ a, ¬G3Wr Sa σ1 m0 ph a → st1.data.dmem.get? a = st.data.dmem.get? a := fun a hw ↦
    hso1 a fun hp ↦ by
      obtain ⟨i, hi, rfl⟩ := hslot a hp
      exact hw (.inl (inRange_add hi))
  have hWr2 : ∀ a, ¬G3Wr Sa σ1 m0 ph a → st2.data.dmem.get? a = st1.data.dmem.get? a := fun a hw ↦
    hso2 a fun hp ↦ by
      rcases hp with hp | hp | hp | hp
      · exact hw (.inr (.inr (.inr (.inl hp))))
      · unfold scratch at hp
        rw [hrsp1] at hp
        exact hw (.inr (.inr (.inr (.inr (.inr hp)))))
      · rcases hp with hp | hp | hp
        · exact hw (.inr (.inl hp))
        · exact hw (.inr (.inr (.inl hp)))
        · exact hp
      · exact hw (.inr (.inr (.inr (.inr (.inl (unm_of_kept hk01 hp))))))
  have hown2 : ∀ p, σ'.own p → σ1.own p ∨ Unm m0 p ∨ InRegions (ph.proof.block 1) p := fun p hp ↦ by
    rcases hrp.2.2.2.2.1 p hp with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl (unm_of_kept hk01 h'))
    · rcases h' with h' | h' | h'
      · exact absurd hp (hno2 p ⟨_, List.mem_singleton_self _, h'⟩)
      · exact .inr (.inr h')
      · exact h'.elim
  have hthree : ∀ p, σ1.own p ∨ Unm m0 p ∨ InRegions (ph.proof.block 1) p →
      σ0.own p ∨ Unm m0 p ∨ Commit.X64.InRegions fr p := fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hrt1.2.2.2 p hp
    · exact .inr (.inl hp)
    · exact hblk p (hproofB p hp)
  refine ⟨hdf2, ?_, hR _ _ (hR _ _ hRd hWr1) hWr2, σ', pv,
    ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2, fun p hp ↦ hthree p (hown2 p hp)⟩, hlsw, hps2, hno2, hdis2, hown2, ?_⟩
  · refine hhole.trans ((HoleKept.of_sameOutside hso1 fun a ha ↦ ?_).trans hhk)
    obtain ⟨i, hi, rfl⟩ := hslot a ha
    exact hA.kept _ (hfent i (by omega)).1
  · rintro p ⟨b, hb', hin⟩
    rcases List.mem_append.mp hb' with hb' | hb'
    · rcases List.mem_append.mp hb' with hb' | hb'
      · rcases hmov with hmov | hmov
        · rw [hmov] at hb'
          exact hblk p ⟨b, List.mem_append_left _ (List.mem_append_left _ hb'), hin⟩
        · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
          exact hthree _ (((hmov b hb').2.2 i hi).1.imp id fun h' ↦ h'.imp (unm_of_kept hk01) id)
      · exact hblk p ⟨b, List.mem_append_left _ (List.mem_append_right _ hb'), hin⟩
    · exact hblk p ⟨b, List.mem_append_right _ hb', hin⟩

end

end

end ProverAsm.Prove.Exec.G3
