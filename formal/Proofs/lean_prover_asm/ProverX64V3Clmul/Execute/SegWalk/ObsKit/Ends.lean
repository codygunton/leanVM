module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move

/-!
# A bit or limb handler's ends (x86-64)

`PutEach.HSpec`'s three ends from the handler's entry as one predicate `Done`, and the steps to
them each handler's tail shares:

- `Done`: the next hint with `HandlerNext`, an error exit with `ErrOut`, or a stop entry;
  `HSpec k entry c fw res` is `Done k c fw res` eventually from the entry (`hspec_of`);
- `err_done`: an error exit other than 9593 after `err_exit`, the model's fault;
- `next_done`: at the next hint (250) over the frame and the segment, the machine stepped to `s'`:
  `HandlerNext`;
- `hint_val`: a field of the hint at a cut that re-opened it (region 2, ghost `50`);
- `gOf_nk`, `frame_edge`: a ghost an edge does not give is kept; a leaf writing only frame ranges
  of the piece's to a cut over the frame and the segment (`PutKit.frame_leaf`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF FrIn LPre Shape KeptG rs regions_rs base2
  frame_leaf)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (errExits kept ErrRegs9593 HSpec)
open ProverAsm.Model.Execute (Fault)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A bit or limb handler's end** (`PutEach.HSpec`'s), the model's result `res`. -/
def Done [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (fw : BitVec 64 → Prop) (res : Except Fault (SegMem GPow))
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 250) ∧ ∃ s', res = .ok s' ∧ HandlerNext c fw kept s' st.data) ∨
    (∃ e ∈ errExits, st.pc = Host.addrOf (k + e) ∧ ∃ f tag s', res = .error f ∧
      s'.seg.rows = c.s.seg.rows ∧ ErrOut c fw kept s' (ErrStored c tag) st.data ∧
      (e = 9593 → ErrRegs9593 c st.data)) ∨
    ρ.Stp st

end

public section

variable [Host] {k : Nat} {c : HCtx}

/-- **`HSpec` is `Done` from the entry.** -/
theorem hspec_of {ρ : RunCfg} {entry : Nat} {fw : BitVec 64 → Prop} {res : Except Fault (SegMem GPow)}
    (h : Eventually ρ.tr (Done ρ k c fw res) ⟨c.m0, Host.addrOf (k + entry)⟩) :
    HSpec ρ k entry c fw res := h

/-- **An error exit other than 9593**: the model's fault, the machine `s'` with `c.s`'s rows, the
error stored. -/
theorem err_done {ρ : RunCfg} {fw : BitVec 64 → Prop} {res : Except Fault (SegMem GPow)} {e : Nat}
    (he : e ∈ errExits) (h93 : e ≠ 9593) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + e)) {f : Fault} (hres : res = .error f) {tag : Nat}
    {s' : SegMem GPow} (hrows : s'.seg.rows = c.s.seg.rows)
    (hO : ErrOut c fw kept s' (ErrStored c tag) st.data) : Done ρ k c fw res st :=
  .inr (.inl ⟨e, he, hpc, f, tag, s', hres, hrows, hO, fun h ↦ absurd h h93⟩)

/-- **At the next hint** (a cut `E` over the frame and the segment, RSP `R`, R15 the entry's, its
dirty ranges `DirtyIn` the handler's `fwRs`) with the machine stepped to `s'`: `HandlerNext`. -/
theorem next_done {X : PCtx} (H : HFrame X.d) {fwRs : List (Nat × Nat)} (hfr : FrIn X fwRs)
    {E : Cut2} (hErs : E.rs = rs) (hrsp : E.S.reg .rsp = some (.ptr 0 8))
    (h15 : E.S.reg .r15 = some (.var 15)) (hD : DirtyIn E.dirty fwRs = true)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k X.d.m0 8 (Out X.d) NoH E (PF X fwRs s' Q) g st) :
    HandlerNext X.d (PutEach.frameW X.d fwRs) kept s' st.data := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, -⟩ := hB.p
  have hreg := regions_rs (k := k) (B := E) (rest := []) (by rw [hErs, List.append_nil]) (g := g)
    (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (E.envAt k g st.data).regions[0]? = some (X.d.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : (E.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  exact ⟨exit_endG H hB h0 hrsp
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; exact h15) hdf
    (fun _ hd hp ↦ dirty_fw H hD h0 h1 hd hp), σ2, h2, tb2, hs.mono fun _ h ↦ wp_W H hfr h⟩

/-- **A field of the hint** at a cut that re-opened it (the frame, the segment, then the hint's
`n` bytes at ghost `50`; its dirty ranges in the frame and the segment): the load is the field's
value. -/
theorem hint_val (H : HandlerPre c) {B : Cut2} {n : Nat} (hrs : B.rs = rs ++ [(50, n)])
    (hd : ∀ x ∈ B.dirty, (x.1 = 0 ∧ x.2.2 ≤ 2808) ∨ (x.1 = 1 ∧ x.2.2 ≤ 272))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH B P g st) (h17 : g 17 = c.R - 8#64) (h20 : g 20 = c.sa)
    (h50 : g 50 = c.q) {off m v : Nat} (hv : WordAt c.m0.dmem (c.q + BitVec.ofNat 64 off) m v)
    (hm : off + m ≤ hintBytes) : (B.envAt k g st.data).load 2 off m = BitVec.ofNat 64 v :=
  hint_load (by rw [base2 (k := k) (B := B) (j := 50) (n := n) hrs]; exact h50)
    (fun _ hi ↦ hint_same H hrs hd hA h17 h20 hi) hv hm

/-- **A ghost an edge does not give** is as it was. -/
theorem gOf_nk {σ : List (Nat × Sym)} {i : Nat} (h : σ.lookup i = none) {B : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} : gOf σ (B.envAt k g d) i = g i := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

/-- **A leaf that writes frame ranges** of the piece's `fr` from `A` (the frame, the segment, then
`restA`; RSP `R`) to `B` over the frame and the segment, the machine stepped to `s'` at both, its
new ghosts `σ` keeping the kit's (`PutKit.frame_leaf`). -/
theorem frame_edge {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} (L : LPre X fr os)
    {A B : Cut2} {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA)
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) (SB : Shape B [] os) (hBa : B.aliases = [])
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) {s' : SegMem GPow} {Q : SegHdrs → Prop}
    (hPF : P g st.data → PF X fr s' Q g st.data) (hso : s'.seg.own = X.d.s.seg.own)
    {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none)
    (hok : edgeOk2 σ A B 2 S lim = true) (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (hlimF : ∀ q ∈ lim, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧ (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr)
    {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    (hP : PF X fr s' Q (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k X.d.m0 8 (Out X.d) NoH B P' (gOf σ (A.envAt k g st.data)) st' :=
  have hg' : Gh X (gOf σ (A.envAt k g st.data)) := (hPF hA.p).1.over L.ex hσ
  frame_leaf L hArs hArsp hA hPF hso hok hcov hlimF hg' hm hpc SB.fresh
    (fun q hq ↦ by rw [hBa] at hq; cases hq) (SB.bd L hg') hP

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
