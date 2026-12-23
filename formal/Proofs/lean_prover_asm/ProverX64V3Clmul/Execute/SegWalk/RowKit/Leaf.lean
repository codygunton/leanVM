module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Seg
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Next
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Stop
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
import Mathlib.Tactic.IntervalCases

/-!
# An opcode handler's row piece (x86-64): a leaf at a cut

(`Arith.Row.Next`, `Edge`, `Evals`, `Leaf`'s, for any op.)

- `gh_of`: the ghosts `Gh` across an edge whose `σ` keeps them;
- `next`: a leaf at a cut, from the edge's check (`edgeOk2`, `covered` on the frame, the segment
  and the GOT slot; a write to a region from `3` on lies in a born region, the heap part);
- `stop_at`: a leaf at a stop entry, RSP `R`;
- `env_gh`, `frame_nums`, `inLim_cls`, `leaf_same`, `W_rows`, `Seg.rows`: a leaf's writes
  classified, the rows' tables at a cut;
- `rsp_at`, `loads`, `inLim_one`: the code's values at a cut;
- `leaf_seg`, `leaf_seg0`: a leaf keeps the machine on its segment;
- `nw_sub`, `apart_sub`, `fresh2_at`: a cut's new region.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith (rows_of_step)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The ghosts `Gh` names. -/
def ghKeys : List Nat := [17, 20, 27, 33]

/-- A range of the cut's regions from `3` on lies in a born region. -/
def highBorn (A : Cut2) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q ↦ decide (q.1 < 3) || (A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))

/-- The ranges of the frame, the segment and the GOT slot among `l`: what `covered` checks (the
born regions' are the callees', `Out`). -/
def low (l : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := l.filter (·.1 < 3)

/-- The ranges of a leaf's writes: the frame's below the rows' area, the segment's, or a region's
from `3` on. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 1160)) || (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    decide (3 ≤ q.1)

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-! ## A leaf at a cut -/

/-- **The ghosts across an edge** whose `σ` keeps `Gh`'s. -/
theorem gh_of {σ : List (Nat × Sym)} (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hg : r.Gh g) :
    r.Gh (gOf σ (A.envAt k g d)) := by
  simp only [ghKeys, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨h17, h20, h27, h33⟩ := hσ
  exact ⟨(Arith.Reads.RC.gOf_keep h17).trans hg.base, (Arith.Reads.RC.gOf_keep h20).trans hg.sa,
    (Arith.Reads.RC.gOf_keep h27).trans hg.got, (Arith.Reads.RC.gOf_keep h33).trans hg.pc⟩

/-- A byte of a high range, in a born region: the heap part. -/
theorem born_out {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k r.m 8 r.O r.OutU A P' g st) {l : List (Nat × Nat × Nat)}
    (hl : highBorn A l = true) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) l a) :
    (∃ q ∈ l, q.1 < 3 ∧ InLim (A.envAt k g st.data) [q] a) ∨ r.OutU g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem] at hq'
  rcases hq' with hlt | ⟨hborn, hsz⟩
  · exact .inl ⟨q, hq, hlt, q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
  · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hsz
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    exact .inr ((hA.born q.1 hborn b sz hb' i hi).imp id fun h ↦ Option.isNone_iff_eq_none.2 h)

omit [Host] in
/-- The ranges of `l` below region `3`. -/
theorem inLim_low {env : Env} {l : List (Nat × Nat × Nat)} {q : Nat × Nat × Nat} (hq : q ∈ l)
    (hlt : q.1 < 3) {a : BitVec 64} (ha : InLim env [q] a) : InLim env (low l) a := by
  obtain ⟨q', hq', rest⟩ := ha
  rw [List.mem_singleton] at hq'
  rw [hq'] at rest
  exact ⟨q, List.mem_filter.2 ⟨hq, by simpa using hlt⟩, rest⟩

/-- **A leaf at a cut**: the edge's check, the frame's, the segment's and the GOT slot's ranges
covered, the others born; `B`'s new regions `Fresh2`, its aliases, its own facts `Q'`. -/
theorem next {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : r.At k A Q g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p S lim = true)
    (hcov : (low (A.dirty ++ lim)).all (covered σ [] A B) = true)
    (hhi : highBorn A (A.dirty ++ lim) = true)
    (hσ : ghKeys.all (fun j ↦ σ.lookup j == none) = true)
    (hfr : Fresh2 r.m st'.data r.O B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = [])
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    r.At k B Q' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  have hg' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  refine hA.next hm hpc hok hfr hal (fun q hq ↦ by rw [hbd] at hq; cases hq) (fun a ha ↦ ?_)
    ⟨hg', hm.df.trans hdf, hQ⟩
  rcases ha with ha | ha
  · rcases born_out hA hhi ha with ⟨q, hq, hlt, hin⟩ | h
    · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ ↦ rfl) hcov (inLim_low hq hlt hin))
    · exact .inr h
  · exact .inr ha

/-- **A leaf at a stop**: RSP `R` (region 0's `8`), the 8 bytes below it the frame's. -/
theorem stop_at {A : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {d' : MachineData} (hA : At2 k r.m 8 r.O r.OutU A P' g st)
    (hreg : (A.envAt k g st.data).regions[0]? = some (r.c.R - 8#64, 2808)) {S : SState}
    (hm : Match (A.envAt k g st.data) S d') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {i : Nat} {Stp : MachineState → Prop}
    (hstop : ∀ m : MachineData, Mapped m.dmem (rspOf m - 8#64) 8 → NoWrap (rspOf m - 8#64) 8 →
      Eventually (step1 Host.exe) Stp ⟨m, Host.addrOf (k + i)⟩) :
    Eventually (step1 Host.exe) Stp ⟨d', Host.addrOf (k + i)⟩ := by
  have hr : rspOf d' = r.c.R := by
    show d'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hreg]
    exact BitVec.sub_add_cancel _ _
  have hk := hm.kept_ro hA.wf
  have hnw : NoWrap (r.c.R - 8#64) 2808 := hA.wf.noWrap 0 _ _ hreg
  refine hstop d' (fun i hi ↦ ?_) (by rw [hr]; unfold NoWrap at *; omega)
  rw [hr]
  exact hk _ (hA.wf.mapped 0 _ _ hreg i (by omega))

/-! ## A leaf's writes -/

/-- **A cut's environment** over the frame, the segment and the GOT slot. -/
theorem env_gh {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (r.c.R - 8#64, 2808) ∧
      (B.envAt k g d).regions[1]? = some (r.c.sa, 272) ∧
      (B.envAt k g d).regions[2]? = some (gotAddr "malloc", 8) ∧
      (B.envAt k g d).mem0 = d.dmem ∧ (∀ j, (B.envAt k g d).vars j = g j) := by
  have := regions_gh (k := k) hrs hg (d := d)
  refine ⟨by rw [this]; rfl, by rw [this]; rfl, by rw [this]; rfl, rfl, fun _ ↦ rfl⟩

/-- The frame's bounds as numbers. -/
theorem frame_nums (P : r.Pre) :
    8 ≤ r.c.R.toNat ∧ (r.c.R - 8#64).toNat = r.c.R.toNat - 8 ∧ r.c.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT := P.on.rt.1.1
  rw [P.mid.rsp] at hT
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hnw : NoWrap (frameReg r.c.R).1 (frameReg r.c.R).2 := P.fr.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  exact ⟨by omega, e8, by omega⟩

/-- **A leaf's write, classified**: in the segment, in a region from `3` on, or a frame byte off
the rows' area. -/
theorem inLim_cls (P : r.Pre) {env : Env} (h0 : env.regions[0]? = some (r.c.R - 8#64, 2808))
    (h1 : env.regions[1]? = some (r.c.sa, 272)) {lim : List (Nat × Nat × Nat)}
    (hl : limOk lim = true) {a : BitVec 64} (ha : InLim env lim a) :
    InRange r.c.sa 272 a ∨ InLim env (lim.filter (3 ≤ ·.1)) a ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 a ∧ ¬ rowsArea r.c.R a) := by
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with (⟨e, hle⟩ | ⟨e, hle⟩) | hge
  · rw [e, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨h8, e8, htop⟩ := frame_nums P
    rw [e8] at hlo hhi
    refine .inr (.inr ⟨?_, fun hrw ↦ ?_⟩)
    · show InRange (r.c.R - 8#64) 2808 a
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
      omega
    · have e2 : (r.c.R + 1152#64).toNat = r.c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide hrw)
      rw [e2] at this
      omega
  · rw [e, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnwS : NoWrap r.c.sa 272 := P.on.held.disj.1 _ List.mem_cons_self
    exact .inl ((ProverX64V3Clmul.Runtime.inRange_iff hnwS).2 ⟨by omega, by omega⟩)
  · exact .inr (.inl ⟨q, List.mem_filter.2 ⟨hq, by simpa using hge⟩, b, sz, hb, hlo, hhi⟩)

/-- **A leaf's writes**: memory changed only in its ranges. -/
theorem leaf_same {A B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {d' : MachineData}
    (hA : At2 k r.m 8 r.O r.OutU A P' g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true) :
    Kept st.data.dmem d'.dmem ∧ SameOutside st.data.dmem d'.dmem (InLim (A.envAt k g st.data) lim) :=
  ⟨hm.kept_ro hA.wf, hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)⟩

/-- The piece's own writes miss the rows' area and blocks. -/
theorem W_rows (P : r.Pre) {p : BitVec 64} (hW : r.W p) :
    ¬ rowsArea r.c.R p ∧ ¬ InRegions (rowBlocks r.c.rs) p := by
  have hrsp : rspOf r.m = r.c.R := P.mid.rsp
  rcases hW with h | ⟨h, hna⟩
  · have hS := P.on.rt.1.1
    rw [hrsp] at hS
    have hstkNW : NoWrap (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) :=
      stack_noWrap P.on.rt.1
    have e1 : (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)).toNat = r.c.R.toNat - (r.c.S + 8) := by
      rw [hrsp]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
    have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
    rw [e1] at h1
    refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
    · obtain ⟨-, -, htop⟩ := frame_nums P
      have e2 : (r.c.R + 1152#64).toNat = r.c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide ha)
      rw [e2] at h2
      omega
    · have hap : Apart b.1 b.2 (rspOf r.m - BitVec.ofNat 64 (r.c.S + 8)) (r.c.S + 8 + 8) := by
        have e : rspOf r.m - BitVec.ofNat 64 (r.c.S + 8) = r.c.R - 8#64 - BitVec.ofNat 64 r.c.S := by
          rw [hrsp, BitVec.ofNat_add]; ring
        rw [e]
        exact P.off.stack b hb
      exact not_inRange_of_apart' (P.rows.live b hb).2.2 hstkNW hap hpb h
  · exact ⟨hna, fun ⟨b, hb, hpb⟩ ↦ not_inRange_of_apart' (P.rows.live b hb).2.2 P.fr.noWrap
      (P.rows.frame b hb) hpb h⟩

variable {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow} {tbc : Option GPowHdr} {d : MachineData}

/-- **The rows' tables at a cut**, the machine's rows the piece's entry's. -/
theorem Seg.rows (P : r.Pre) (hS : r.Seg σc hc sc tbc d) (hrows : sc.seg.rows = r.s.seg.rows) :
    RowsAt σc d.dmem r.c.R sc.seg r.c.rs ∧ Arith.RowsOff r.c hc sc tbc :=
  rows_of_step hS.step P.on.held P.on.rt.2.2.1 P.fr P.rows P.off hrows fun _ h ↦ W_rows P h

/-! ## The code's values at a cut -/

/-- **RSP `R` at a cut** whose RSP is region 0's `8`. -/
theorem rsp_at {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st) :
    rspOf st.data = r.c.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hrsp]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [(base_gh (k := k) hrs hA.p.1).1]
  exact BitVec.sub_add_cancel _ _

/-- **The segment's words** at a cut, the machine on its segment. -/
theorem loads {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = rs0 ++ more)
    {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    (H : SegHeld σc d.dmem r.c.sa hc sc r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc) :
    SegLoads (B.envAt k g d) hc sc r.c.pgt r.c.n :=
  Arith.Reads.segLoads H (base_gh (k := k) hrs hg).2.1

/-! ## A leaf keeps the machine on its segment -/

/-- **A leaf from a cut whose machine is on its segment as `sc`**, its writes in the segment, in
the ranges from region `3` on (what a call on the segment writes, `hhi`) and frame bytes off the
rows' area: the machine on its segment as `sc'` after it, given `sc'` held there. -/
theorem leaf_seg (P : r.Pre) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    {sc' : SegMem GPow} (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true) (hl : limOk lim = true)
    (hhi : ∀ a, InLim (A.envAt k g st.data) (lim.filter (3 ≤ ·.1)) a →
      SegW r.c.sa hc sc.seg r.c.pg r.c.n a)
    (hown : sc'.seg.own = sc.seg.own) (hg : sc'.mem.g = sc.mem.g) {hc' : SegHdrs}
    (hH : SegHeld σc d'.dmem r.c.sa hc' sc' r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (hb : hc'.blocks = hc.blocks := by rfl)
    (he : ∀ c ∈ emptyCtrls hc', c ∈ emptyCtrls hc := by exact fun _ h ↦ h) :
    r.Seg σc hc' sc' tbc d' := by
  obtain ⟨hg0, hdf, -⟩ := hA.p
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg0 (d := st.data)
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  refine Seg.write P hS (rsp_at hrs hrsp hA) hdf (X := fun a ↦ InRange r.c.sa 272 a ∨
    InLim (A.envAt k g st.data) (lim.filter (3 ≤ ·.1)) a) hk (hso.mono fun a ha ↦ ?_) hown hg ?_ hH hb he
  · rcases inLim_cls P h0 h1 hl ha with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  · rintro a (h | h)
    · exact .inl h
    · exact hhi a h

/-- A leaf without writes keeps the machine on its segment. -/
theorem leaf_seg0 (P : r.Pre) {A B : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = rs0 ++ more)
    (hrsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k A Q g st)
    (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    (hok : edgeOk2 σ A B p S [] = true) :
    r.Seg σc hc sc tbc d' ∧ ∀ a, d'.dmem.get? a = st.data.dmem.get? a := by
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have he : ∀ a, d'.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hso a fun ⟨q, hq, _⟩ ↦ by cases hq
  exact ⟨leaf_seg P hrs hrsp hA hS hm hok rfl (fun a ⟨q, hq, _⟩ ↦ by cases hq) rfl rfl
    (hS.step.held.agree hk fun a _ ↦ he a), he⟩

end RC

/-! ## A cut's new region -/

omit [Host] in
/-- **A sub-range of a region that does not wrap**: `len > 0` bytes at `o`. -/
theorem nw_sub {b : BitVec 64} {n o len : Nat} (hnw : NoWrap b n) (hol : o + len ≤ n)
    (hlen : 0 < len) :
    NoWrap (b + BitVec.ofNat 64 o) len ∧ (b + BitVec.ofNat 64 o).toNat = b.toNat + o := by
  unfold NoWrap at *
  have e : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_of_lt (by omega)
  exact ⟨by rw [e]; omega, e⟩

omit [Host] in
/-- **A sub-range of a region apart from another** is apart from it. -/
theorem apart_sub {b x : BitVec 64} {n m o len : Nat} (hnw : NoWrap b n) (hol : o + len ≤ n)
    (hlen : 0 < len) (h : Apart b n x m) : Apart (b + BitVec.ofNat 64 o) len x m := by
  have e := (nw_sub hnw hol hlen).2
  unfold Apart at *
  rw [e]
  omega

/-- **`Fresh2` for a cut's new region at `p`** (`B`'s regions the base ones, then `more`, the new
one last): data memory now, not wrapping, apart from the frame, the segment, the GOT slot unless
both are read-only, and `more`'s; not the outer memory if not born, else outer memory or unmapped
at the entry. -/
theorem RC.fresh2_at {B : Cut2} {more : List (Nat × Nat)} {j len : Nat}
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro) {g' : Nat → BitVec 64}
    (hg : r.Gh g') {d : MachineData}
    (hmap : Mapped d.dmem (g' j) len) (hnw : NoWrap (g' j) len)
    (hF : Apart (g' j) len (r.c.R - 8#64) 2808) (hS : Apart (g' j) len r.c.sa 272)
    (hG : (3 + more.length) ∉ B.ro → Apart (g' j) len (gotAddr "malloc") 8)
    (hM : ∀ q ∈ more, Apart (g' j) len (g' q.1) q.2)
    (hout : (3 + more.length) ∉ B.born → ∀ i < len, ¬ r.O (g' j + BitVec.ofNat 64 i))
    (hborn : (3 + more.length) ∈ B.born → ∀ i < len,
      r.O (g' j + BitVec.ofNat 64 i) ∨ r.m.dmem.get? (g' j + BitVec.ofNat 64 i) = none) :
    Fresh2 r.m d r.O B g' (3 + more.length) := by
  intro q hq b n hb
  rw [Cut.regions_get, hrs] at hb
  have hlen : (rs0 ++ more ++ [(j, len)]).length = 3 + more.length + 1 := by
    simp [rs0]; omega
  have hq' : q = 3 + more.length := by
    rcases Nat.lt_or_ge q (3 + more.length + 1) with h | h
    · omega
    · rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  subst hq'
  have e : (rs0 ++ more ++ [(j, len)])[3 + more.length]? = some (j, len) := by
    have h3 : (rs0 ++ more).length = 3 + more.length := by
      simp only [List.length_append, rs0, List.length_cons, List.length_nil]
    rw [List.getElem?_append_right (by omega), h3, Nat.sub_self]; rfl
  rw [e] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro ↦ ?_, hout, hborn⟩
  rw [Cut.regions_get, hrs] at hb2
  rcases Nat.lt_or_ge r2 3 with h3 | h3
  · rw [List.append_assoc, List.getElem?_append_left (by simp [rs0]; omega)] at hb2
    interval_cases r2 <;>
      simp only [rs0, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [hg.base]; exact hF
    · rw [hg.sa]; exact hS
    · rw [hg.got]
      rcases hro with h' | h'
      · exact hG h'
      · exact absurd h2ro h'
  · have hlt : r2 < 3 + more.length := by
      rcases Nat.lt_or_ge r2 (3 + more.length) with h | h
      · exact h
      · rcases Nat.lt_or_ge r2 (3 + more.length + 1) with h' | h'
        · omega
        · rw [List.getElem?_eq_none (by simp [rs0]; omega)] at hb2; cases hb2
    rw [List.getElem?_append_left (by simp [rs0]; omega),
      List.getElem?_append_right (by simp [rs0]; omega)] at hb2
    simp only [show rs0.length = 3 from rfl, Option.map_eq_some_iff, Prod.mk.injEq] at hb2
    obtain ⟨x, hx, rfl, rfl⟩ := hb2
    exact hM x (List.mem_of_getElem? hx)

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
