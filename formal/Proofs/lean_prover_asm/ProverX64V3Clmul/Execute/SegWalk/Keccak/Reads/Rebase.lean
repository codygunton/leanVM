module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Entry
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: a row piece rebased at a cut

Each read starts the bump kit afresh on the machine it reached (`RowKit.RC.after`, as
`Deref.Read`'s copy does). `At.rebase` moves a cut of a row piece to the piece rebased at the
cut's machine, when the cut's registers and words are ghosts the rebase keeps or the segment
(`RbOk`); `dirty_fw` gives `RowKit.RC.Pre.after`'s frame side condition for the reads' cuts: every
byte they may write is `KECCAK`'s (`fw`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 kitDirty mkCut)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A cut's value the rebase keeps**: a ghost from 18 on but the kit's (20, 27, 33), or the
segment's base. -/
def RbOk : Sym → Bool
  | .var j => decide (18 ≤ j) && j != 20 && j != 27 && j != 33
  | .ptr r o => r == 1 && o == 0
  | _ => false

/-- Each of the reads' dirty ranges is the segment's, the return slot or inside one of `fwOffs`. -/
def DirtyFw (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q ↦ (q.1 == 1 && decide (q.2.2 ≤ 272)) || (q.1 == 0 && (decide (q.2.2 ≤ 8) ||
    fwOffs.any fun f ↦ decide (f.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ f.1 + 8 + f.2)))

end

public section

theorem dirtyFw_read : DirtyFw (kitDirty ++ readDirty) = true := by decide

variable [Host] {k : Nat} {r : RC}

/-- A value the rebase keeps evaluates alike at the cut and at the rebased cut. -/
theorem rbOk_eval {B : Cut2} (hrs : B.rs = rs0 ++ []) {g : Nat → BitVec 64} (hg : r.Gh g)
    {sc : SegMem GPow} {d : MachineData} {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr}
    (P' : (r.after sc d σc hc tbc).Pre) {x : Sym} (hx : RbOk x = true) :
    x.eval (B.envAt k ((r.after sc d σc hc tbc).gE g) d) = x.eval (B.envAt k g d) := by
  have hg' := RowKit.RC.gE_gh P'.toLoc g
  match x, hx with
  | .var j, hx =>
    simp only [RbOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hx
    obtain ⟨⟨⟨h18, h20⟩, h27⟩, h33⟩ := hx
    show (RowKit.RC.gE _ g) j = g j
    simp only [RowKit.RC.gE, show ¬ j < 18 by omega, h20, h27, h33, ↓reduceIte]
  | .ptr q o, hx =>
    simp only [RbOk, Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    show (B.envAt k _ d).base 1 + _ = (B.envAt k g d).base 1 + _
    rw [(RowKit.RC.base_gh (k := k) hrs hg' (d := d)).2.1,
      (RowKit.RC.base_gh (k := k) hrs hg (d := d)).2.1]
    rfl

/-- **A cut of the piece is the same cut of the piece rebased at its machine**: an entry-like cut
(`mkCut D i [] regs ws`) whose registers and words are values the rebase keeps. -/
theorem At.rebase {D : List (Nat × Nat × Nat)} {i : Nat} {regs : List (Reg64 × Sym)}
    {ws : List Write} {ret : Nat} {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k (mkCut D i [] regs ws (ret := ret)) Q g st)
    {sc : SegMem GPow} {σc : RtState} {hc : SegHdrs} {tbc : Option GPowHdr}
    (P' : (r.after sc st.data σc hc tbc).Pre)
    (hregs : regs.all (fun p ↦ RbOk p.2 &&
      ((mkCut D i [] regs ws (ret := ret)).S.reg p.1 == some p.2)) = true)
    (hws : ws.all (fun w ↦ w.r == 0 && RbOk w.v) = true)
    {Q' : (Nat → BitVec 64) → MachineData → Prop}
    (hQ : Q' ((r.after sc st.data σc hc tbc).gE g) st.data) :
    (r.after sc st.data σc hc tbc).At k (mkCut D i [] regs ws (ret := ret)) Q'
      ((r.after sc st.data σc hc tbc).gE g) ⟨st.data, Host.addrOf (k + i)⟩ := by
  have hg := hA.p.1
  have hg' := RowKit.RC.gE_gh P'.toLoc g
  have hrs : (mkCut D i [] regs ws (ret := ret)).rs = rs0 ++ [] := rfl
  refine RowKit.RC.entry_at P'.toLoc g (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) hQ
  · have h := List.all_eq_true.1 hregs p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    show st.data.regs.get64 p.1 = p.2.eval ((mkCut D i [] regs ws (ret := ret)).envAt k
      ((r.after sc st.data σc hc tbc).gE g) st.data)
    rw [rbOk_eval hrs hg P' h.1]
    exact hA.m.regs p.1 p.2 h.2
  · have h := List.all_eq_true.1 hws w hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hk := hA.m.known w (show w ∈ (mkCut D i [] regs ws (ret := ret)).S.known from
      List.mem_append_right _ hw) j hj
    show st.data.dmem.get? (((mkCut D i [] regs ws (ret := ret)).envAt k
      ((r.after sc st.data σc hc tbc).gE g) st.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval ((mkCut D i [] regs ws (ret := ret)).envAt k
        ((r.after sc st.data σc hc tbc).gE g) st.data)) j)
    rw [rbOk_eval hrs hg P' h.2, h.1, (RowKit.RC.base_gh (k := k) hrs hg' (d := st.data)).1]
    rw [h.1, (RowKit.RC.base_gh (k := k) hrs hg (d := st.data)).1] at hk
    exact hk

/-- **The reads' dirty frame bytes are `KECCAK`'s writes** (`Pre.after`'s side condition). -/
theorem dirty_fw (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ [])
    (hd : B.dirty = kitDirty ++ readDirty ++ []) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} {p : BitVec 64} (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p)
    (hin : InLim (B.envAt k g d) B.dirty p) : fw r.c p := by
  obtain ⟨h8, htop⟩ := Arith.Back.frame_nums P.op
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  rw [hd, List.append_nil] at hq
  have hq' := List.all_eq_true.1 dirtyFw_read q hq
  rw [RowKit.RC.regions_gh (k := k) hrs hg] at hb
  obtain ⟨n0, hn0⟩ : ∃ n0, q.1 = n0 := ⟨_, rfl⟩
  rw [hn0] at hb hq'
  have hlt : n0 < 3 := (List.getElem?_eq_some_iff.mp hb).1
  interval_cases n0 <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · -- the frame
    have hq'' : q.2.2 ≤ 8 ∨ ∃ f ∈ fwOffs, f.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ f.1 + 8 + f.2 := by
      simpa using hq'
    rw [e8] at h1 h2
    rcases hq'' with hq8 | ⟨f, hf, hf1, hf2⟩
    · refine .inl ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
      omega
    · refine .inr ⟨f, hf, ?_⟩
      have hb' := List.all_eq_true.1 fwOffs_bnd f hf
      simp only [decide_eq_true_eq] at hb'
      have eq1 : (r.c.R + BitVec.ofNat 64 f.1).toNat = r.c.R.toNat + f.1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eq1]; omega), eq1]
      omega
  · -- the segment, apart from the frame
    exfalso
    have h272 : q.2.2 ≤ 272 := by simpa using hq'
    have hap : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
    have hnw : NoWrap (r.c.R - 8#64) 2808 := P.fr.noWrap
    have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
    unfold Apart at hap
    rw [e8] at hap hpn
    omega
  · simp at hq'

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
