module

public import ProverX64V3Clmul.KeccakGkr.Layer.Bind.Trade
import ProverAsm.Heavy

/-!
# `bind`: the memory of its run

`Call`: a call's parameters. `Mem c sp pf pv hq pts σ d`: what the run from the call `c` keeps in the memory `d`: one step (`Trade`) from the
entry that gives back the proof's and the point's old blocks, the `ProverState` with the sponge `sp`, the proof `pf` and its block `pv`, the
point `pts` in the buffer `hq`. `Saved c d`: the five saved registers on the stack.

- `Mem.start`: the entry; `Mem.write`: after writes to the stack, the challenge, the value or the sponge;
- `Mem.add`, `Mem.grow`: after a growth of the proof and of the point;
- `Mem.rtPre`, `Mem.disjoint`: what a callee's precondition takes; `Mem.post`: `BindPost`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 hiding rcAddr
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- A call's parameters. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  a : Args
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  h : PsHeap
  cs : List E
  pt : List E
  hp : VecHdr
  m : MachineData

/-- The saved registers, from RSP after the pushes. -/
def saves : List (Nat × Reg64) := [(0, .rbx), (8, .r12), (16, .r13), (24, .r14), (32, .r15)]

namespace Call

variable (c : Call)

/-- The stack below RSP after the pushes. -/
abbrev n1 : Nat := 8 + addScalarStack c.S

/-- RSP after the pushes. -/
def base : BitVec 64 := rspOf c.m - BitVec.ofNat 64 40

/-- The blocks that the call may give back. -/
abbrev old : List Region := given c.h c.hp

/-- A byte of the stack below the pushes. -/
def Low (q : BitVec 64) : Prop := InRange (c.base - BitVec.ofNat 64 c.n1) c.n1 q

/-- The bytes that `bind` writes, but its blocks'. -/
def W (q : BitVec 64) : Prop := scratch c.m (bindStack c.S) q ∨ InRegions c.a.own q

variable [Kraken.Labels]

/-- The regions of the call that no callee takes. -/
def statics : List Region := stackRegion c.m (bindStack c.S) :: c.a.extra ++ [(c.a.ps, psSize), (addrOf tabLabel, 16)]

/-- The call's precondition. -/
def Pre : Prop := BindPre c.rt c.S c.σ c.a c.sponge c.proof c.openings c.h c.cs c.pt c.hp c.m

end Call

/-- **The memory `d` of the run from `c`**, the runtime at `σ`. -/
structure Mem [Kraken.Labels] (c : Call) (sp : Sponge) (pf : List UInt8) (pv hq : VecHdr) (pts : List E) (σ : RtState) (d : DataMem) : Prop where
  tr : Trade c.rt c.W c.old (pv.block 1 ++ hq.block f192Bytes) c.σ c.m.dmem σ d
  ps : ProverStateAt σ d c.a.ps sp pf c.openings { c.h with proof := pv }
  gr : sp.ground = none
  pt : PointAt σ d c.a.pa hq pts
  ap : ∀ x ∈ hq.block f192Bytes, ∀ y ∈ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks, Apart x.1 x.2 y.1 y.2

/-- **The five saved registers** on the stack. -/
def Saved (c : Call) (d : DataMem) : Prop :=
  ∀ p ∈ saves, ∀ j < 8, d.get? (c.base + BitVec.ofNat 64 (p.1 + j)) = some (Sym.byteOf (reg c.m p.2) j)

end

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem esBytes_length : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, esBytes_length xs, NativeProver.Transcript.length_toBytes, List.length_cons]
    show 24 + _ = _
    omega

/-! ## The entry -/

/-- RSP's numbers. -/
theorem Call.Pre.nums (P : c.Pre) : 48 + addScalarStack c.S ≤ (rspOf c.m).toNat ∧ (rspOf c.m).toNat + 8 ≤ 2 ^ 64 ∧
    (rspOf c.m).toNat % 16 = 8 ∧ c.base.toNat = (rspOf c.m).toNat - 40 ∧
    (c.base - BitVec.ofNat 64 c.n1).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := by
  obtain ⟨⟨h16, -⟩, -, ⟨-, -, ⟨⟨h1, h2, -⟩, -⟩, -⟩, -⟩ := P
  have h1 : 48 + addScalarStack c.S ≤ (rspOf c.m).toNat := h1
  have e : c.base.toNat = (rspOf c.m).toNat - 40 := Fragment.sub_toNat (by omega)
  refine ⟨h1, h2, h16, e, ?_⟩
  rw [Fragment.sub_toNat (by rw [e]; show 8 + addScalarStack c.S ≤ _; omega), e]
  show _ - (8 + addScalarStack c.S) = _
  omega

theorem Call.Pre.low_iff (P : c.Pre) {q : BitVec 64} :
    c.Low q ↔ (rspOf c.m).toNat - (48 + addScalarStack c.S) ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat - 40 := by
  obtain ⟨h1, h2, -, e, e2⟩ := P.nums
  unfold Call.Low
  rw [Sym.inRange_iff (by rw [e2]; show _ + (8 + addScalarStack c.S) ≤ _; omega), e2]
  show _ ∧ _ < _ + (8 + addScalarStack c.S) ↔ _
  omega

theorem Call.Pre.stk_iff (P : c.Pre) {q : BitVec 64} : InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q ↔
    (rspOf c.m).toNat - (48 + addScalarStack c.S) ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat + 8 := by
  obtain ⟨h1, h2, -⟩ := P.nums
  have e : (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := Fragment.sub_toNat h1
  show InRange (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) q ↔ _
  rw [Sym.inRange_iff (by rw [e]; show _ + (48 + addScalarStack c.S + 8) ≤ _; omega), e]
  show _ ∧ _ < _ + (48 + addScalarStack c.S + 8) ↔ _
  omega

theorem Call.Pre.scratch_iff (P : c.Pre) {q : BitVec 64} : scratch c.m (bindStack c.S) q ↔
    (rspOf c.m).toNat - (48 + addScalarStack c.S) ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat := by
  obtain ⟨h1, h2, -⟩ := P.nums
  have e : (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)).toNat = (rspOf c.m).toNat - (48 + addScalarStack c.S) := Fragment.sub_toNat h1
  unfold scratch
  rw [Sym.inRange_iff (by rw [e]; show _ + (48 + addScalarStack c.S) ≤ _; omega), e]
  show _ ∧ _ < _ + (48 + addScalarStack c.S) ↔ _
  omega

/-- **The regions' places at the entry.** -/
structure Geo (c : Call) : Prop where
  nw : ∀ r ∈ c.statics, NoWrap r.1 r.2
  nwB : ∀ b ∈ c.h.blocks ++ c.hp.block f192Bytes, NoWrap b.1 b.2
  front : (stackRegion c.m (bindStack c.S) :: c.a.extra).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  ps : ∀ r ∈ stackRegion c.m (bindStack c.S) :: c.a.extra, Apart r.1 r.2 c.a.ps psSize
  blocks : ∀ r ∈ c.statics, ∀ b ∈ c.h.blocks ++ c.hp.block f192Bytes, Apart r.1 r.2 b.1 b.2
  point : ∀ x ∈ c.hp.block f192Bytes, ∀ y ∈ (c.a.ps, psSize) :: c.h.blocks, Apart x.1 x.2 y.1 y.2
  tab : ∀ r ∈ stackRegion c.m (bindStack c.S) :: c.a.own, Apart (addrOf tabLabel) 16 r.1 r.2

omit [Kraken.Labels] in
theorem apart_symm {r b : Region} (h : Apart r.1 r.2 b.1 b.2) : Apart b.1 b.2 r.1 r.2 := by unfold Apart at h ⊢; omega

theorem Call.Pre.geo (P : c.Pre) : Geo c := by
  obtain ⟨-, -, ⟨-, -, -, hps, ⟨hnw, hpw⟩, -⟩, -, ⟨-, -, tn, -, ta⟩, -⟩ := P
  have hpw' : ((stackRegion c.m (bindStack c.S) :: c.a.extra) ++ (c.hp.block f192Bytes ++ (c.a.ps, psSize) :: c.h.blocks)).Pairwise
      fun a b ↦ Apart a.1 a.2 b.1 b.2 := by simpa only [List.cons_append, List.append_assoc] using hpw
  have hnw' : ∀ r ∈ (stackRegion c.m (bindStack c.S) :: c.a.extra) ++ (c.hp.block f192Bytes ++ (c.a.ps, psSize) :: c.h.blocks),
      NoWrap r.1 r.2 := by simpa only [List.cons_append, List.append_assoc] using hnw
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.mp hpw'
  obtain ⟨-, h4, h5⟩ := List.pairwise_append.mp h2
  have h6 := (List.pairwise_cons.mp h4).1
  refine ⟨fun r hr ↦ ?_, fun b hb ↦ ?_, h1, fun r hr ↦ h3 r hr (c.a.ps, psSize) (by simp), fun r hr b hb ↦ ?_, h5, fun r hr ↦ ta r ?_⟩
  · simp only [Call.statics, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | rfl | rfl
    · exact hnw' r (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact hnw' _ (by simp)
    · exact tn
  · refine hnw' b ?_
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    tauto
  · simp only [Call.statics, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hr | rfl | rfl
    · refine h3 r (by simpa only [List.mem_cons] using hr) b ?_
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto
    · rcases List.mem_append.mp hb with hb | hb
      · exact h6 b hb
      · exact apart_symm (h5 b hb _ List.mem_cons_self)
    · refine ta b ?_
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto
  · simp only [List.mem_append, List.mem_cons] at hr ⊢
    tauto

omit [Kraken.Labels] in
/-- The blocks that may be given back are live at the entry. -/
theorem given_sub {b : Region} (hb : b ∈ c.old) : b ∈ c.h.blocks ++ c.hp.block f192Bytes := by
  simp only [Call.old, given, List.mem_append] at hb ⊢
  exact hb.imp_left ProverAsm.Transcript.X64Tier.ObserveSite.proof_block

theorem Call.Pre.oldLive (P : c.Pre) : ∀ b ∈ c.old, b ∈ c.σ.live := fun b hb ↦ by
  obtain ⟨-, -, ⟨-, -, -, hps, -⟩, -, -, -, -, -, -, -, hpt, -⟩ := P
  rcases List.mem_append.mp hb with hb | hb
  · exact ProverAsm.Transcript.X64Tier.ObserveSite.blocks_live hps b (ProverAsm.Transcript.X64Tier.ObserveSite.proof_block hb)
  · exact (hpt.2.1 b hb).1

/-- **The call's own regions are firm at the entry.** -/
theorem Call.Pre.firm (P : c.Pre) {r : Region} (hr : r ∈ c.statics) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    Firm c.σ c.m.dmem c.old q := by
  have G := P.geo
  have hr0 := hr
  refine ⟨?_, ?_, fun ⟨b, hb, hc⟩ ↦ off_of_apart (a := r) (b := b) (G.nw r hr) (G.nwB b (given_sub hb)) (G.blocks r hr b (given_sub hb)) hq hc⟩
  all_goals obtain ⟨-, -, ⟨-, -, ⟨⟨-, -, hst⟩, -, -, hso, -⟩, hps, -, hno, -⟩, hrc, ⟨tb, -, -, tw, -⟩, -, hcl, hcf, hvp, hout, hpt, -⟩ := P
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    simp only [Call.statics, Args.extra, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hst i hi
    · exact ProverAsm.Transcript.X64Tier.BytesAt.mapped hrc i (by rw [ProverAsm.Transcript.X64Tier.Init.length_rc]; exact hi)
    · refine ProverAsm.Transcript.X64Tier.BytesAt.mapped hcf i ?_
      have e : (c.cs.flatMap E.toBytes).length = 72 := by
        rw [esBytes_length, hcl]
      rw [e]
      exact hi
    · exact hvp i hi
    · exact ProverAsm.Transcript.X64Tier.VecHdrAt.mapped hpt.1 i hi
    · exact hout i hi
    · exact ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hps _ List.mem_cons_self i hi
    · exact ProverAsm.Transcript.X64Tier.BytesAt.mapped tb i hi
  · simp only [Call.statics, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | hr | rfl | rfl
    · exact hso q hq
    · exact hno q ⟨r, by simp only [List.mem_cons, List.mem_append]; exact .inr (.inl hr), hq⟩
    · exact hno q ⟨_, List.mem_cons_self, hq⟩
    · exact tw q ⟨_, List.mem_singleton_self _, hq⟩


theorem Call.Pre.liveApart (P : c.Pre) : LiveApart c.σ c.m.dmem := P.2.2.1.2.2.1.2.2.1

/-- The stack below the pushes is the call's. -/
theorem Call.Pre.low_stk (P : c.Pre) {q : BitVec 64} (hq : c.Low q) :
    InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := by
  have := P.low_iff.mp hq
  exact P.stk_iff.mpr (by omega)

/-- The bytes that `bind` writes are in its regions. -/
theorem Call.Pre.w_static (P : c.Pre) {q : BitVec 64} (hq : c.W q) :
    ∃ r ∈ stackRegion c.m (bindStack c.S) :: c.a.own, InRange r.1 r.2 q := by
  rcases hq with hq | ⟨r, hr, hq⟩
  · have := P.scratch_iff.mp hq
    exact ⟨_, List.mem_cons_self, P.stk_iff.mpr (by omega)⟩
  · exact ⟨r, List.mem_cons_of_mem _ hr, hq⟩

omit [Kraken.Labels] in
theorem live_ne {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {x y : Region} (hx : x ∈ σ.live) (h : Apart x.1 x.2 y.1 y.2) : x ≠ y := by
  rintro rfl
  have := (hla.2.2 x hx).2.2.2.2.1
  unfold Apart at h
  omega

/-! ## The memory along the run -/

variable {sp sp' : Sponge} {pf pf' : List UInt8} {pv pv' hq hq' : VecHdr} {pts pts' : List E} {σ σ' : RtState} {d d' : DataMem} {q : BitVec 64}

/-- **The entry's memory.** -/
theorem Mem.start (P : c.Pre) : Mem c c.sponge c.proof c.h.proof c.hp c.pt c.σ c.m.dmem := by
  have G := P.geo
  have hlv := P.oldLive
  have hst : ∀ q, c.W q → ¬ c.σ.own q := fun q hq ↦ by
    obtain ⟨r, hr, hq⟩ := P.w_static hq
    exact (P.firm (by simp only [Args.own, Call.statics, Args.extra, List.mem_cons, List.cons_append, List.nil_append] at hr ⊢; tauto) hq).2.1
  obtain ⟨-, -, ⟨-, -, ⟨-, hinv, hla, -, hgot, hgs⟩, hps, -⟩, -, -, hgr, -, -, -, -, hpt, hga⟩ := P
  refine ⟨Trade.quiet hinv hla hgot hlv (fun _ h ↦ h) (fun _ _ ↦ rfl) hst fun l hl i hi hc ↦ ?_, hps, hgr, hpt, G.point⟩
  rcases hc with hc | ⟨r, hr, hc⟩
  · exact hgs l hl i hi (ProverAsm.Transcript.X64Tier.InRange.mono hc (Nat.le_add_right _ _))
  · exact hga r hr l hl i hi hc

/-- The blocks that the run holds are live. -/
theorem Mem.live (K : Mem c sp pf pv hq pts σ d) : ∀ b ∈ pv.block 1 ++ hq.block f192Bytes, b ∈ σ.live :=
  fun b hb ↦ (K.tr.live b).mpr (.inr hb)

/-- The call's regions are firm along the run. -/
theorem Mem.firm (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {r : Region} (hr : r ∈ c.statics) (hq' : InRange r.1 r.2 q) :
    Firm σ d (pv.block 1 ++ hq.block f192Bytes) q := K.tr.safe (P.firm hr hq')

/-- A byte of the call's regions that `bind` does not write is the entry's. -/
theorem Mem.same (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {r : Region} (hr : r ∈ c.statics) (hq' : InRange r.1 r.2 q) (hw : ¬ c.W q) :
    d.get? q = c.m.dmem.get? q := K.tr.byte (P.firm hr hq') hw

theorem Mem.nwB (K : Mem c sp pf pv hq pts σ d) : ∀ b ∈ { c.h with proof := pv }.blocks ++ hq.block f192Bytes, NoWrap b.1 b.2 := fun b hb ↦ by
  refine (K.tr.liveApart.2.2 b ?_).2.1
  rcases List.mem_append.mp hb with hb | hb
  · exact ProverAsm.Transcript.X64Tier.ObserveSite.blocks_live K.ps b hb
  · exact (K.pt.2.1 b hb).1

/-- **The call's regions are apart from the blocks that the run holds.** -/
theorem Mem.apart (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {r : Region} (hr : r ∈ c.statics) (h0 : 0 < r.2) :
    ∀ b ∈ { c.h with proof := pv }.blocks ++ hq.block f192Bytes, Apart r.1 r.2 b.1 b.2 := fun b hb ↦ by
  have hn := fun {b : Region} ↦ K.tr.beside (b := b) (fun q ↦ P.firm hr) h0 (P.geo.nw r hr)
  rcases List.mem_append.mp hb with hb | hb
  · rcases ProverAsm.Transcript.X64Tier.ObserveSite.blocks_step (h := c.h) hb with hb | hb
    · exact hn (List.mem_append_left _ hb)
    · exact P.geo.blocks r hr b (List.mem_append_left _ hb)
  · exact hn (List.mem_append_right _ hb)

omit [Kraken.Labels] in
/-- The point where its bytes did not change. -/
theorem PointAt.keep {pa : BitVec 64} {X : BitVec 64 → Prop} (h : PointAt σ d pa hq pts) (hs : SameOutside d d' X) (hl : ∀ b ∈ hq.block f192Bytes, b ∈ σ'.live)
    (hm : ∀ b ∈ hq.block f192Bytes, Mapped d' b.1 b.2) (hX : ∀ q, X q → ¬ InRange pa vecSize q ∧ ¬ InRegions (hq.block f192Bytes) q) :
    PointAt σ' d' pa hq pts := by
  refine ⟨ProverAsm.Transcript.X64Tier.VecHdrAt.keep h.1 hs fun i hi hc ↦ (hX _ hc).1 (ProverAsm.Commit.X64.inRange_add pa hi),
    fun b hb ↦ ⟨hl b hb, hm b hb, (h.2.1 b hb).2.2⟩, ProverAsm.Transcript.X64Tier.BytesAt.keep h.2.2 hs fun i hi hc ↦ (hX _ hc).2 ?_⟩
  rw [esBytes_length] at hi
  have hle : pts.length ≤ hq.cap.toNat := h.1.2.2.2
  have hb : hq.block f192Bytes = [(hq.ptr, f192Bytes * hq.cap.toNat)] := by
    unfold VecHdr.block
    refine ite_eq_right fun hc ↦ ?_
    have h0 : pts.length ≤ 0 := by rw [hc] at hle; exact hle
    omega
  rw [hb]
  exact ⟨_, List.mem_singleton_self _, ProverAsm.Commit.X64.inRange_add _ (by show i < 24 * _; omega)⟩

/-- The `ProverState`'s sponge. -/
abbrev Call.fs (c : Call) : Region := (c.a.ps, stateSize)

/-- What a walk writes: the stack, the challenge, the value, the sponge. -/
@[expose] def Call.Wr (c : Call) (q : BitVec 64) : Prop :=
  scratch c.m (bindStack c.S) q ∨ InRange c.a.out 24 q ∨ InRange c.a.vp 24 q ∨ InRange c.a.ps stateSize q

/-- **After writes** to the stack, the challenge, the value and the sponge. -/
theorem Mem.write (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {X : BitVec 64 → Prop} (hk : Kept d d') (hs : SameOutside d d' X)
    (hX : ∀ q, X q → c.Wr q) (hfs : FsAt d' c.a.ps sp') (hgr : sp'.ground = none) : Mem c sp' pf pv hq pts σ d' := by
  have G := P.geo
  have hW : ∀ q, c.Wr q → c.W q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inl hq
    · exact .inr ⟨(c.a.out, f192Bytes), by simp [Args.own], hq⟩
    · exact .inr ⟨(c.a.vp, f192Bytes), by simp [Args.own], hq⟩
    · exact .inr ⟨(c.a.ps, psSize), by simp [Args.own], ProverAsm.Transcript.X64Tier.InRange.mono hq (show stateSize ≤ psSize by decide)⟩
  have hreg : ∀ q, c.Wr q → ∃ r ∈ [stackRegion c.m (bindStack c.S), (c.a.vp, 24), (c.a.out, 24), (c.a.ps, psSize)], InRange r.1 r.2 q ∧ 0 < r.2 := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · have := P.scratch_iff.mp hq
      exact ⟨_, by simp, P.stk_iff.mpr (by omega), Nat.succ_pos _⟩
    · exact ⟨(c.a.out, 24), by simp, hq, Nat.succ_pos _⟩
    · exact ⟨(c.a.vp, 24), by simp, hq, Nat.succ_pos _⟩
    · exact ⟨(c.a.ps, psSize), by simp, ProverAsm.Transcript.X64Tier.InRange.mono hq (show stateSize ≤ psSize by decide), Nat.succ_pos _⟩
  have hsub : ∀ r ∈ [stackRegion c.m (bindStack c.S), (c.a.vp, 24), (c.a.out, 24), (c.a.ps, psSize)], r ∈ c.statics := by
    simp [Call.statics, Args.extra]
  have hB : ∀ q, X q → ¬ InRegions ({ c.h with proof := pv }.blocks ++ hq.block f192Bytes) q := fun q hq ⟨b, hb, hc⟩ ↦ by
    obtain ⟨r, hr, hin, h0⟩ := hreg q (hX q hq)
    exact off_of_apart (a := r) (b := b) (G.nw r (hsub r hr)) (K.nwB b hb) (K.apart P (hsub r hr) h0 b hb) hin hc
  have hpa : ∀ q, X q → ¬ InRange c.a.pa vecSize q := fun q hq hc ↦ by
    have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
    have f := G.front
    have g := G.ps (c.a.pa, vecSize) (by simp [Args.extra])
    simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
    obtain ⟨⟨-, -, -, f1, -⟩, -, -, ⟨f2, -⟩, f3, -⟩ := f
    obtain ⟨r, hr, hin, -⟩ := hreg q (hX q hq)
    have hap : Apart r.1 r.2 c.a.pa vecSize := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [f1, f2, apart_symm (r := (c.a.pa, vecSize)) (b := (c.a.out, 24)) f3, apart_symm (r := (c.a.pa, vecSize)) (b := (c.a.ps, psSize)) g]
    exact off_of_apart (a := r) (b := (c.a.pa, vecSize)) (G.nw r (hsub r hr)) (G.nw _ hpaS) hap hin hc
  have t : Trade c.rt X (pv.block 1 ++ hq.block f192Bytes) (pv.block 1 ++ hq.block f192Bytes) σ d σ d' :=
    Trade.quiet K.tr.inv K.tr.liveApart K.tr.got K.live hk (hs.mono fun _ h ↦ .inl h) (fun q hq ↦ by
      obtain ⟨r, hr, hin, -⟩ := hreg q (hX q hq)
      exact (K.firm P (hsub r hr) hin).2.1) fun l hl i hi hc ↦ by
      obtain ⟨-, -, ⟨-, -, ⟨-, -, -, -, -, hgs⟩, -⟩, -, -, -, -, -, -, -, -, hga⟩ := P
      rcases hW _ (hX _ hc) with hc | ⟨r, hr, hc⟩
      · exact hgs l hl i hi (ProverAsm.Transcript.X64Tier.InRange.mono hc (Nat.le_add_right _ _))
      · exact hga r hr l hl i hi hc
  refine ⟨K.tr.trans t P.liveApart P.oldLive fun q hq ↦ hW q (hX q hq),
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep_fs_rt K.ps hfs hs (fun q hq ↦ ⟨fun hc ↦ ?_, fun ⟨b, hb, hc⟩ ↦ hB q hq ⟨b, List.mem_append_left _ hb, hc⟩⟩)
      (ProverAsm.Transcript.X64Tier.ObserveSite.blocks_live K.ps), hgr,
    K.pt.keep hs (fun b hb ↦ (K.pt.2.1 b hb).1) (fun b hb i hi ↦ hk _ ((K.pt.2.1 b hb).2.1 i hi)) fun q hq ↦
      ⟨hpa q hq, fun ⟨b, hb, hc⟩ ↦ hB q hq ⟨b, List.mem_append_right _ hb, hc⟩⟩, K.ap⟩
  have hnp : NoWrap c.a.ps psSize := G.nw (c.a.ps, psSize) (by simp [Call.statics])
  have hpsin := ProverAsm.Transcript.X64Tier.InRange.of_off hc (by decide) hnp
  have hX' := hX q hq
  have g := G.ps
  simp only [Args.extra, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at g
  obtain ⟨g1, -, -, g2, -, g3⟩ := g
  rcases hX' with h | h | h | h
  · have := P.scratch_iff.mp h
    exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.ps, psSize)) (G.nw _ List.mem_cons_self) hnp g1 (P.stk_iff.mpr (by omega)) hpsin
  · exact off_of_apart (a := (c.a.out, 24)) (b := (c.a.ps, psSize)) (G.nw (c.a.out, 24) (by simp [Call.statics, Args.extra])) hnp g3 h hpsin
  · exact off_of_apart (a := (c.a.vp, 24)) (b := (c.a.ps, psSize)) (G.nw (c.a.vp, 24) (by simp [Call.statics, Args.extra])) hnp g2 h hpsin
  · have hnp' : c.a.ps.toNat + 288 ≤ 2 ^ 64 := hnp
    have e : (c.a.ps + BitVec.ofNat 64 proofOff).toNat = c.a.ps.toNat + 240 := Sym.toNat_add_ofNat _ _ (by show _ + 240 < _; omega)
    rw [Sym.inRange_iff (by show _ + 240 ≤ _; omega)] at h
    rw [Sym.inRange_iff (by rw [e]; show _ + 48 ≤ _; omega), e] at hc
    have : stateSize = 240 := rfl
    omega

/-- **A growth of the proof**: a step of the transcript that writes the stack and the `ProverState`. -/
theorem Mem.add (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {W' : BitVec 64 → Prop}
    (t : ProverAsm.Contract.GrindSite.TrStep c.rt W' c.a.ps { c.h with proof := pv } σ d σ' pv' d') (hW : ∀ q, W' q → scratch c.m (bindStack c.S) q)
    (hps : ProverStateAt σ' d' c.a.ps sp' pf' c.openings { c.h with proof := pv' }) (hgr : sp'.ground = none) :
    Mem c sp' pf' pv' hq pts σ' d' := by
  have G := P.geo
  have t := Trade.of_trStep t
  have hla := K.tr.liveApart
  have hpl : ∀ b ∈ pv.block 1, b ∈ σ.live := fun b hb ↦ K.live b (List.mem_append_left _ hb)
  have hql : ∀ b ∈ hq.block f192Bytes, b ∈ σ.live := fun b hb ↦ K.live b (List.mem_append_right _ hb)
  have hne : ∀ b ∈ hq.block f192Bytes, b ∉ pv.block 1 := fun b hb hc ↦
    live_ne hla (hql b hb) (K.ap b hb b (List.mem_cons_of_mem _ (ProverAsm.Transcript.X64Tier.ObserveSite.proof_block (h := { c.h with proof := pv }) hc))) rfl
  have hqf : ∀ b ∈ hq.block f192Bytes, ∀ q, InRange b.1 b.2 q → Firm σ d (pv.block 1) q := fun b hb q hq ↦ firm_live hla hpl (hql b hb) (hne b hb) hq
  have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpf : ∀ q, InRange c.a.pa vecSize q → Firm σ d (pv.block 1) q := fun q hq ↦
    have h := K.firm P hpaS hq
    ⟨h.1, h.2.1, fun hc ↦ h.2.2 (inRegions_append.mpr (.inl hc))⟩
  have g1 : Apart (rspOf c.m - BitVec.ofNat 64 (bindStack c.S)) (bindStack c.S + 8) c.a.pa vecSize := by
    have f := G.front
    simp only [Args.extra, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at f
    exact f.1.2.2.2.1
  have hwpa : ∀ q, W' q ∨ InRange c.a.ps psSize q → ¬ InRange c.a.pa vecSize q := fun q hq hc ↦ by
    rcases hq with hq | hq
    · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := (c.a.pa, vecSize)) (G.nw _ List.mem_cons_self) (G.nw _ hpaS) g1
        (ProverAsm.Transcript.X64Tier.InRange.mono (hW q hq) (Nat.le_add_right _ _)) hc
    · exact off_of_apart (a := (c.a.pa, vecSize)) (b := (c.a.ps, psSize)) (G.nw _ hpaS) (G.nw (c.a.ps, psSize) (by simp [Call.statics]))
        (G.ps _ (by simp [Args.extra])) hc hq
  have hwb : ∀ q, W' q ∨ InRange c.a.ps psSize q → ¬ InRegions (hq.block f192Bytes) q := fun q hq' ⟨b, hb, hc⟩ ↦ by
    rcases hq' with hq' | hq'
    · exact off_of_apart (a := stackRegion c.m (bindStack c.S)) (b := b) (G.nw _ List.mem_cons_self) (K.nwB b (List.mem_append_right _ hb))
        (K.apart P List.mem_cons_self (Nat.succ_pos _) b (List.mem_append_right _ hb)) (ProverAsm.Transcript.X64Tier.InRange.mono (hW q hq') (Nat.le_add_right _ _)) hc
    · exact off_of_apart (a := b) (b := (c.a.ps, psSize)) (K.nwB b (List.mem_append_right _ hb)) (G.nw (c.a.ps, psSize) (by simp [Call.statics]))
        (K.ap b hb _ List.mem_cons_self) hc hq'
  refine ⟨K.tr.trans (t.frame hql hne) P.liveApart P.oldLive fun q hq ↦ ?_, hps, hgr, ?_, fun x hx y hy ↦ ?_⟩
  · exact hq.imp (hW q) fun hq ↦ ⟨(c.a.ps, psSize), by simp [Args.own], hq⟩
  · refine K.pt.keep (X := fun q ↦ ¬ (InRange c.a.pa vecSize q ∨ InRegions (hq.block f192Bytes) q)) (fun q hq ↦ ?_)
      (fun b hb ↦ (t.live b).mpr (.inl ⟨hql b hb, hne b hb⟩)) (fun b hb i hi ↦ (t.safe (hqf b hb _ (ProverAsm.Commit.X64.inRange_add _ hi))).1)
      fun q hq ↦ not_or.mp hq
    rcases not_not.mp hq with hq | ⟨b, hb, hq⟩
    · exact t.byte (hpf q hq) fun hc ↦ hwpa q hc hq
    · exact t.byte (hqf b hb q hq) fun hc ↦ hwb q hc ⟨b, hb, hq⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · exact K.ap x hx _ List.mem_cons_self
    · rcases ProverAsm.Transcript.X64Tier.ObserveSite.blocks_step (h := { c.h with proof := pv }) hy with hy | hy
      · exact t.beside (hqf x hx) (hla.2.2 x (hql x hx)).2.2.2.2.1 (K.nwB x (List.mem_append_right _ hx)) hy
      · exact K.ap x hx y (List.mem_cons_of_mem _ hy)

/-- **A growth of the point**: a step that gives its block back, and writes the stack and the `Vec`'s capacity and pointer. -/
theorem Mem.grow (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) {W' : BitVec 64 → Prop}
    (t : Trade c.rt W' (hq.block f192Bytes) (hq'.block f192Bytes) σ d σ' d')
    (hW : ∀ q, W' q → scratch c.m (bindStack c.S) q ∨ InRange c.a.pa 16 q) (hpt : PointAt σ' d' c.a.pa hq' pts) :
    Mem c sp pf pv hq' pts σ' d' := by
  have G := P.geo
  have hla := K.tr.liveApart
  have hql : ∀ b ∈ hq.block f192Bytes, b ∈ σ.live := fun b hb ↦ K.live b (List.mem_append_right _ hb)
  have hpl := ProverAsm.Transcript.X64Tier.ObserveSite.blocks_live K.ps
  have hne : ∀ b ∈ { c.h with proof := pv }.blocks, b ∉ hq.block f192Bytes := fun b hb hc ↦
    live_ne hla (hpl b hb) (K.ap b hc b (List.mem_cons_of_mem _ hb)) rfl
  have hpb : ∀ b ∈ pv.block 1, b ∈ { c.h with proof := pv }.blocks := fun b hb ↦
    ProverAsm.Transcript.X64Tier.ObserveSite.proof_block (h := { c.h with proof := pv }) hb
  have hpsS : (c.a.ps, psSize) ∈ c.statics := by simp [Call.statics]
  have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpf : ∀ y ∈ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks, ∀ q, InRange y.1 y.2 q → Firm σ d (hq.block f192Bytes) q := fun y hy q hq ↦ by
    rcases List.mem_cons.mp hy with rfl | hy
    · have h := K.firm P hpsS hq
      exact ⟨h.1, h.2.1, fun hc ↦ h.2.2 (inRegions_append.mpr (.inr hc))⟩
    · exact firm_live hla hql (hpl y hy) (hne y hy) hq
  have hw : ∀ y ∈ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks, ∀ q, W' q → ¬ InRange y.1 y.2 q := fun y hy q hq hc ↦ by
    have hnwy : NoWrap y.1 y.2 := by
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [G.nw _ hpsS, K.nwB y (List.mem_append_left _ hy)]
    have key : ∀ r ∈ c.statics, 0 < r.2 → Apart r.1 r.2 c.a.ps psSize → InRange r.1 r.2 q → False := fun r hr h0 hap hin ↦ by
      refine off_of_apart (a := r) (b := y) (G.nw r hr) hnwy ?_ hin hc
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [hap, K.apart P hr h0 y (List.mem_append_left _ hy)]
    rcases hW q hq with hq | hq
    · exact key _ List.mem_cons_self (Nat.succ_pos _) (G.ps _ List.mem_cons_self) (ProverAsm.Transcript.X64Tier.InRange.mono hq (Nat.le_add_right _ _))
    · exact key _ hpaS (Nat.succ_pos _) (G.ps _ (by simp [Args.extra])) (ProverAsm.Transcript.X64Tier.InRange.mono hq (show 16 ≤ vecSize by decide))
  refine ⟨K.tr.trans (t.frame (F := pv.block 1) (fun b hb ↦ hpl b (hpb b hb)) fun b hb ↦ hne b (hpb b hb)).swap P.liveApart P.oldLive fun q hq ↦ ?_, ?_,
    K.gr, hpt, fun x hx y hy ↦ ?_⟩
  · exact (hW q hq).imp id fun hq ↦ ⟨(c.a.pa, vecSize), by simp [Args.own], ProverAsm.Transcript.X64Tier.InRange.mono hq (show 16 ≤ vecSize by decide)⟩
  · refine ProverAsm.Transcript.X64Tier.ProverStateAt.keep_rt K.ps (R := fun q ↦ ¬ InRegions ((c.a.ps, psSize) :: { c.h with proof := pv }.blocks) q)
      (fun q hq ↦ ?_) (fun q hq ↦ ⟨fun hc ↦ hq ⟨_, List.mem_cons_self, hc⟩, fun ⟨b, hb, hc⟩ ↦ hq ⟨b, List.mem_cons_of_mem _ hb, hc⟩⟩)
      fun b hb ↦ (t.live b).mpr (.inl ⟨hpl b hb, hne b hb⟩)
    obtain ⟨y, hy, hq⟩ := not_not.mp hq
    exact t.byte (hpf y hy q hq) fun hc ↦ hw y hy q hc hq
  · refine apart_symm (t.beside (hpf y hy) ?_ ?_ hx)
    · rcases List.mem_cons.mp hy with rfl | hy
      exacts [Nat.succ_pos _, (hla.2.2 y (hpl y hy)).2.2.2.2.1]
    · rcases List.mem_cons.mp hy with rfl | hy
      exacts [G.nw _ hpsS, K.nwB y (List.mem_append_left _ hy)]

/-! ## What a callee's precondition takes -/

/-- **The runtime's precondition** with `n` bytes of stack, in a state with RSP on the call's stack. -/
theorem Mem.rtPre {md : MachineData} {n : Nat} (K : Mem c sp pf pv hq pts σ md.dmem) (P : c.Pre)
    (h1 : (rspOf c.m).toNat - (48 + addScalarStack c.S) + n ≤ (rspOf md).toNat) (h2 : (rspOf md).toNat ≤ (rspOf c.m).toNat) :
    RtPre c.rt n σ md := by
  obtain ⟨n1, n2, -, -, -⟩ := P.nums
  have e := Fragment.sub_toNat (x := rspOf md) (n := n) (by omega)
  have hin : ∀ q, scratchRet md n q → InRange (stackRegion c.m (bindStack c.S)).1 (stackRegion c.m (bindStack c.S)).2 q := fun q hq ↦ by
    unfold scratchRet at hq
    rw [Sym.inRange_iff (by rw [e]; omega), e] at hq
    exact P.stk_iff.mpr (by omega)
  have hmem : stackRegion c.m (bindStack c.S) ∈ c.statics := List.mem_cons_self
  refine ⟨⟨by omega, by omega, fun i hi ↦ (K.firm P hmem (hin _ (ProverAsm.Commit.X64.inRange_add _ hi))).1⟩, K.tr.inv, K.tr.liveApart,
    fun q hq ↦ (K.firm P hmem (hin q hq)).2.1, K.tr.got, fun l hl i hi hq ↦ ?_⟩
  obtain ⟨-, -, ⟨-, -, ⟨-, -, -, -, -, hgs⟩, -⟩, -⟩ := P
  exact hgs l hl i hi (hin _ hq)

/-- **The regions and the blocks are pairwise apart** along the run. -/
theorem Mem.disjoint (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) :
    Disjoint (stackRegion c.m (bindStack c.S) :: (c.a.extra ++ hq.block f192Bytes) ++ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks) := by
  have G := P.geo
  have e : stackRegion c.m (bindStack c.S) :: (c.a.extra ++ hq.block f192Bytes) ++ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks =
      (stackRegion c.m (bindStack c.S) :: c.a.extra) ++ (hq.block f192Bytes ++ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks) := by
    simp only [List.cons_append, List.append_assoc]
  have hsub : ∀ r ∈ stackRegion c.m (bindStack c.S) :: c.a.extra, r ∈ c.statics ∧ 0 < r.2 := by
    intro r hr
    refine ⟨by simp only [Call.statics]; exact List.mem_append_left _ hr, ?_⟩
    simp only [Args.extra, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact Nat.succ_pos _
  rw [e]
  refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨G.front, List.pairwise_append.mpr ⟨?_, K.ps.2.2.2.2.2.2.2, K.ap⟩, fun r hr b hb ↦ ?_⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact G.nw r (hsub r hr).1
    · rcases List.mem_append.mp hr with hr | hr
      · exact K.nwB r (List.mem_append_right _ hr)
      · rcases List.mem_cons.mp hr with rfl | hr
        exacts [G.nw (c.a.ps, psSize) (by simp [Call.statics]), K.nwB r (List.mem_append_left _ hr)]
  · unfold VecHdr.block
    split
    exacts [.nil, List.pairwise_singleton _ _]
  · rcases List.mem_append.mp hb with hb | hb
    · exact K.apart P (hsub r hr).1 (hsub r hr).2 b (List.mem_append_right _ hb)
    · rcases List.mem_cons.mp hb with rfl | hb
      exacts [G.ps r hr, K.apart P (hsub r hr).1 (hsub r hr).2 b (List.mem_append_left _ hb)]

/-- None of the call's regions is the runtime's. -/
theorem Mem.notOwned (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) : NotOwned σ ((c.a.ps, psSize) :: c.a.extra ++ hq.block f192Bytes) := fun q ⟨r, hr, hin⟩ ↦ by
  simp only [List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | hr | hr
  · exact (K.firm P (by simp [Call.statics]) hin).2.1
  · exact (K.firm P (by simp only [Call.statics, List.cons_append, List.mem_cons, List.mem_append]; exact .inr (.inl hr)) hin).2.1
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact K.tr.liveApart.1 r (K.live r (List.mem_append_right _ hr)) i hi

/-- **The point with one more element**, written after the last one. -/
theorem Mem.push {r : E} (K : Mem c sp pf pv hq pts σ d) (P : c.Pre) (hroom : pts.length < hq.cap.toNat) (hk : Kept d d')
    (hs : SameOutside d d' fun q ↦ InRange (c.a.pa + 16#64) 8 q ∨ InRange (hq.ptr + BitVec.ofNat 64 (24 * pts.length)) 24 q)
    (hlen : WordAt d' (c.a.pa + 16#64) 8 (pts.length + 1)) (hr : BytesAt d' (hq.ptr + BitVec.ofNat 64 (24 * pts.length)) r.toBytes) :
    Mem c sp pf pv hq (pts ++ [r]) σ d' := by
  have G := P.geo
  have hla := K.tr.liveApart
  have hpaS : (c.a.pa, vecSize) ∈ c.statics := by simp [Call.statics, Args.extra]
  have hpsS : (c.a.ps, psSize) ∈ c.statics := by simp [Call.statics]
  have hb : hq.block f192Bytes = [(hq.ptr, f192Bytes * hq.cap.toNat)] := by
    unfold VecHdr.block
    exact ite_eq_right fun hc ↦ by rw [hc] at hroom; exact absurd hroom (Nat.not_lt_zero _)
  have hbm : (hq.ptr, f192Bytes * hq.cap.toNat) ∈ hq.block f192Bytes := by rw [hb]; exact List.mem_singleton_self _
  have hnwB : hq.ptr.toNat + 24 * hq.cap.toNat ≤ 2 ^ 64 := (K.pt.2.1 _ hbm).2.2
  have hnwP : c.a.pa.toNat + 24 ≤ 2 ^ 64 := G.nw _ hpaS
  have e1 : (hq.ptr + BitVec.ofNat 64 (24 * pts.length)).toNat = hq.ptr.toNat + 24 * pts.length := Sym.toNat_add_ofNat _ _ (by omega)
  have e2 : (c.a.pa + 16#64).toNat = c.a.pa.toNat + 16 := Sym.toNat_add_ofNat _ 16 (by omega)
  have hel : ∀ q, InRange (hq.ptr + BitVec.ofNat 64 (24 * pts.length)) 24 q → InRange hq.ptr (f192Bytes * hq.cap.toNat) q := fun q hq' ↦ by
    rw [Sym.inRange_iff (by omega)] at hq'
    rw [Sym.inRange_iff hnwB]
    show _ ∧ _ < _ + 24 * _
    omega
  have hlw : ∀ q, InRange (c.a.pa + 16#64) 8 q → InRange c.a.pa vecSize q := fun q hq' ↦ by
    rw [Sym.inRange_iff (by omega)] at hq'
    rw [Sym.inRange_iff hnwP]
    show _ ∧ _ < _ + 24
    omega
  have hX : ∀ y ∈ (c.a.ps, psSize) :: { c.h with proof := pv }.blocks, ∀ q, InRange (c.a.pa + 16#64) 8 q ∨
      InRange (hq.ptr + BitVec.ofNat 64 (24 * pts.length)) 24 q → ¬ InRange y.1 y.2 q := fun y hy q hq' hc ↦ by
    have hnwy : NoWrap y.1 y.2 := by
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [G.nw _ hpsS, K.nwB y (List.mem_append_left _ hy)]
    rcases hq' with hq' | hq'
    · refine off_of_apart (a := (c.a.pa, vecSize)) (b := y) (G.nw _ hpaS) hnwy ?_ (hlw q hq') hc
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [G.ps _ (by simp [Args.extra]), K.apart P hpaS (Nat.succ_pos _) y (List.mem_append_left _ hy)]
    · exact off_of_apart (a := (hq.ptr, f192Bytes * hq.cap.toNat)) (b := y) hnwB hnwy (K.ap _ hbm y hy) (hel q hq') hc
  have t : Trade c.rt (InRange (c.a.pa + 16#64) 8) (pv.block 1 ++ hq.block f192Bytes) (pv.block 1 ++ hq.block f192Bytes) σ d σ d' :=
    Trade.quiet K.tr.inv hla K.tr.got K.live hk (hs.mono fun q h ↦ h.imp_right fun h ↦ inRegions_append.mpr (.inr ⟨_, hbm, hel q h⟩))
      (fun q hq' ↦ (K.firm P hpaS (hlw q hq')).2.1) fun l hl i hi hc ↦ by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hga⟩ := P
        exact hga (c.a.pa, vecSize) (by simp [Args.own]) l hl i hi (hlw _ hc)
  refine ⟨K.tr.trans t P.liveApart P.oldLive fun q hq' ↦ .inr ⟨(c.a.pa, vecSize), by simp [Args.own], hlw q hq'⟩,
    ProverAsm.Transcript.X64Tier.ProverStateAt.keep_rt K.ps hs (fun q hq' ↦ ⟨fun hc ↦ hX _ List.mem_cons_self q hq' hc,
      fun ⟨b, hb, hc⟩ ↦ hX b (List.mem_cons_of_mem _ hb) q hq' hc⟩) (ProverAsm.Transcript.X64Tier.ObserveSite.blocks_live K.ps), K.gr,
    ⟨⟨?_, ?_, ?_, ?_⟩, fun b hb ↦ ⟨(K.pt.2.1 b hb).1, fun i hi ↦ hk _ ((K.pt.2.1 b hb).2.1 i hi), (K.pt.2.1 b hb).2.2⟩, ?_⟩, K.ap⟩
  · refine ProverAsm.Transcript.X64Tier.WordAt.keep K.pt.1.1 hs fun i hi hc ↦ ?_
    have e : (c.a.pa + BitVec.ofNat 64 i).toNat = c.a.pa.toNat + i := Sym.toNat_add_ofNat _ _ (by omega)
    have hin : InRange c.a.pa vecSize (c.a.pa + BitVec.ofNat 64 i) := ProverAsm.Commit.X64.inRange_add _ (show i < 24 by omega)
    rcases hc with hc | hc
    · rw [Sym.inRange_iff (by omega)] at hc; omega
    · exact off_of_apart (a := (c.a.pa, vecSize)) (b := (hq.ptr, f192Bytes * hq.cap.toNat)) hnwP hnwB
        (K.apart P hpaS (Nat.succ_pos _) _ (List.mem_append_right _ hbm)) hin (hel _ hc)
  · refine ProverAsm.Transcript.X64Tier.WordAt.keep K.pt.1.2.1 hs fun i hi hc ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Sym.addr_add] at hc
    have e : (c.a.pa + BitVec.ofNat 64 (8 + i)).toNat = c.a.pa.toNat + (8 + i) := Sym.toNat_add_ofNat _ _ (by omega)
    have hin : InRange c.a.pa vecSize (c.a.pa + BitVec.ofNat 64 (8 + i)) := ProverAsm.Commit.X64.inRange_add _ (show 8 + i < 24 by omega)
    rcases hc with hc | hc
    · rw [Sym.inRange_iff (by omega)] at hc; omega
    · exact off_of_apart (a := (c.a.pa, vecSize)) (b := (hq.ptr, f192Bytes * hq.cap.toNat)) hnwP hnwB
        (K.apart P hpaS (Nat.succ_pos _) _ (List.mem_append_right _ hbm)) hin (hel _ hc)
  · rw [List.length_append]; exact hlen
  · rw [List.length_append]; exact hroom
  · rw [List.flatMap_append]
    refine ProverAsm.Transcript.X64Tier.BytesAt.append (ProverAsm.Transcript.X64Tier.BytesAt.keep K.pt.2.2 hs fun i hi hc ↦ ?_) ?_
    · rw [esBytes_length] at hi
      have e : (hq.ptr + BitVec.ofNat 64 i).toNat = hq.ptr.toNat + i := Sym.toNat_add_ofNat _ _ (by omega)
      have hin : InRange hq.ptr (f192Bytes * hq.cap.toNat) (hq.ptr + BitVec.ofNat 64 i) :=
        ProverAsm.Commit.X64.inRange_add _ (show i < 24 * hq.cap.toNat by omega)
      rcases hc with hc | hc
      · exact off_of_apart (a := (c.a.pa, vecSize)) (b := (hq.ptr, f192Bytes * hq.cap.toNat)) hnwP hnwB
          (K.apart P hpaS (Nat.succ_pos _) _ (List.mem_append_right _ hbm)) (hlw _ hc) hin
      · rw [Sym.inRange_iff (by omega)] at hc; omega
    · rw [esBytes_length]
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using hr

/-- **The postcondition** from the run's memory at the return. -/
theorem Mem.post {m' : MachineData} {r v : E} (K : Mem c sp pf pv hq (c.pt ++ [r]) σ m'.dmem) (P : c.Pre)
    (hdr : Prove.drive (ProverAsm.Model.KeccakGkr.Layer.bindRound c.cs) c.sponge c.proof = some ((r, v), sp, pf))
    (hregs : ∀ g, calleeSaved g = true → reg m' g = reg c.m g) (hdf : m'.df = false) (hout : BytesAt m'.dmem c.a.out r.toBytes)
    (hvp : BytesAt m'.dmem c.a.vp v.toBytes) (hpush : Pushed c.pt.length c.hp hq) :
    BindPost c.rt c.S c.σ c.a c.sponge c.proof c.openings c.h c.cs c.pt c.hp c.m m' := by
  refine ⟨r, v, sp, pf, hdr, σ, pv, hq, ⟨⟨hregs, K.tr.kept⟩, K.tr.inv, K.tr.liveApart, K.tr.same.mono fun q hq ↦ ?_, fun q hq ↦ ?_, K.tr.got, K.tr.threads⟩,
    K.ps, K.gr, hout, hvp, K.pt, hpush, K.tr.live, fun b hb ↦ ?_, K.notOwned P, K.disjoint P, hdf⟩
  · rcases hq with hq | hq | (hq | hq) | hq
    · exact .inl hq
    · exact .inr (.inr (.inr hq))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (inRegions_append.mpr (.inl hq))))
    · exact .inr (.inr (.inl (inRegions_append.mpr (.inr hq))))
  · exact (K.tr.own q hq).imp_right (.imp_right fun h ↦ inRegions_append.mpr (.inr h))
  · have hl := K.tr.liveApart.2.2 b (K.live b hb)
    refine ⟨hl.1, hl.2.1, fun i hi ↦ ⟨K.tr.block _ ⟨b, hb, ProverAsm.Commit.X64.inRange_add _ hi⟩, K.tr.liveApart.1 b (K.live b hb) i hi, fun hs ↦ ?_⟩⟩
    exact (K.firm P (r := stackRegion c.m (bindStack c.S)) List.mem_cons_self hs).2.2 ⟨b, hb, ProverAsm.Commit.X64.inRange_add _ hi⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
