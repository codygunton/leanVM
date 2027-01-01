module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PerfCores.Quota.Kit
public import ProverAsm.Runtime.X64.Topology.Stat.Contract
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the path and the line of the cgroup quota's code

Both segments that read the cgroup's quota hold two `Vec`s in the frame: the path, at `24`, and the text of a file, at
`72`. `PV` is the state that holds them, the blocks `B` and the words `ws` besides. Its lemmas are the calls:

- `PV.pop`, `PV.starts`, `PV.fsExists`, `PV.quota`: `PathBuf::pop`, `starts_with`, `exists` and `quota_v1`'s closure;
- `PV.reserve`, `PV.cpy`: the path grows, and bytes are copied into it.

`PV.step` is a walk, and `PV.go0`, `PV.goR`, `PV.goW`, `PV.goS` its cases: the frame only, one range that is read, a
part of the path that is written, a call through a GOT slot. `Cr.freeIf` is a buffer's conditional `free`. `close_run`:
from directive `2362`, where the path and the text are gone, the cgroup's path is freed, and the segment ends
(`QuotaEnd`).
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.PathBack (PathOrd bt PopSpec popLabel)
open ProverAsm.Runtime.Topo.PathFwd (StartsWithSpec startsWithLabel)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

@[expose] public section

/-- The offsets of the other words that the two segments keep. -/
abbrev wk : List Nat := [16, 48, 56, 64, 104, 112, 120, 280, 288, 320]

/-- The blocks. -/
abbrev pL (C P D Q : BitVec 64) (B : List Blk) : List Blk := bufBlk P C.toNat ++ (bufBlk Q D.toNat ++ B)

/-- The words. -/
abbrev pW (C P E D Q N : BitVec 64) (ws : List (Nat × BitVec 64)) : List (Nat × BitVec 64) :=
  vecW 24 C P E ++ (vecW 72 D Q N ++ ws)

/-- **The path** (capacity `C`, address `P`, length `E`) **and the text** (`D`, `Q`, `N`), the blocks `B` and the words
`ws` besides. -/
structure PV [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B : List Blk) (ws : List (Nat × BitVec 64)) (d : Nat) (C P E D Q N : BitVec 64) (m : MachineData) : Prop where
  cr : ∃ σ, Cr rt S σ0 tb R m0 d σ (pL C P D Q B) (pW C P E D Q N ws) m
  le : E.toNat ≤ C.toNat
  le2 : N.toNat ≤ D.toNat
  wk : ∀ q ∈ ws, q.1 ∈ wk

/-- **What a leaf of a walk gives**, the writes `lim`: the state, with the path's length `E` if the walk left it alone
(`pv`), or the length that it wrote (`pvE`); and the bytes of the blocks outside the ranges `Ws` that it may write. -/
structure PLf [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (B : List Blk) (ws : List (Nat × BitVec 64)) (C P E D Q N : BitVec 64) (Ws : List Blk)
    (lim : List (Nat × Nat × Nat)) (env : Env) (k : Nat) (m : MachineData) (lf : Leaf) (st : MachineState) : Prop where
  pv : missOk [40] lim = true → ∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) →
    PV rt S σ0 tb R m0 B ws d C P E D Q N st.data
  pvE : ∀ (d : Nat) (v : Sym) (E' : BitVec 64), lf.S.reg .rsp = some (.ptr 0 (d : Int)) →
    (∀ i < 8, findWrite 0 (40 + i) lf.S.mem = some (v, i)) → v.eval env = E' → E'.toNat ≤ C.toNat →
      PV rt S σ0 tb R m0 B ws d C P E' D Q N st.data
  hm : Match env lf.S st.data
  hc : CondsOk env lf.conds
  pc : lf.stop.Ok env k st
  ro : lf.S.mem = [] → st.data.dmem = m.dmem
  fr : (lim.all fun q ↦ q.1 == 0) = true → ∀ o < fsz + 8, (∀ q ∈ lim, o < q.2.1 ∨ q.2.2 ≤ o) →
    st.data.dmem.get? (HashSet.fr fsz m0 + BitVec.ofNat 64 o) = m.dmem.get? (HashSet.fr fsz m0 + BitVec.ofNat 64 o)
  keep : ∀ q, InBlks (pL C P D Q B) q → (∀ w ∈ Ws, ¬ InRange w.1 w.2 q) → st.data.dmem.get? q = m.dmem.get? q

/-- **A call's return** to directive `j`, the callee-saved registers kept. -/
def Ret [Host] (k j : Nat) (st st' : MachineState) : Prop :=
  st'.pc = Host.addrOf (k + j) ∧ ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r

/-- The words of the segments' end: the cgroup file's buffer and the cgroup's path. -/
abbrev endW (cb pb cg ag : BitVec 64) : List (Nat × BitVec 64) := [(48, cg), (104, ag), (112, cb), (120, pb)]

/-- The blocks that the two segments get. -/
abbrev endB (cb pb cg ag : BitVec 64) : List Blk := bufBlk pb cb.toNat ++ bufBlk ag cg.toNat

end

set_option Elab.async false

sym_walk w2362 := run code jumpTargets [526] 2362 (slotS "free")
sym_walk w2367 := run code jumpTargets [526] 2367 frameS

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {R B : List Blk}
  {m0 m : MachineData} {ws : List (Nat × BitVec 64)} {C P E D Q N : BitVec 64}

omit [Kraken.Labels] in
theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
theorem in72 {w : List Nat} (h : ∀ q ∈ ws, q.1 ∈ w) : ∀ q ∈ vecW 72 D Q N ++ ws, q.1 ∈ [72, 80, 88] ++ w :=
    fun q hq ↦ by
  rw [List.mem_append] at hq ⊢
  refine hq.imp (fun hq ↦ ?_) (h q)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp

omit [Kraken.Labels] in
theorem in24 {w : List Nat} (h : ∀ q ∈ ws, q.1 ∈ w) :
    ∀ q ∈ pW C P E D Q N ws, q.1 ∈ [24, 32, 40] ++ ([72, 80, 88] ++ w) :=
    fun q hq ↦ by
  rw [List.mem_append] at hq ⊢
  refine hq.imp (fun hq ↦ ?_) (in72 h q)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> simp

omit [Kraken.Labels] in
theorem pW_sub {ws' : List (Nat × BitVec 64)} (h : ∀ q ∈ ws', q ∈ ws) :
    ∀ q ∈ pW C P E D Q N ws', q ∈ pW C P E D Q N ws := fun q hq ↦ by
  rw [List.mem_append, List.mem_append] at hq ⊢
  exact hq.imp id (Or.imp id (h q))

omit [Kraken.Labels] in
theorem mem_path : ∀ b ∈ bufBlk P C.toNat, b ∈ pL C P D Q B := fun _ h ↦ List.mem_append_left _ h

omit [Kraken.Labels] in
theorem mem_line : ∀ b ∈ bufBlk Q D.toNat, b ∈ pL C P D Q B := fun _ h ↦
  List.mem_append_right _ (List.mem_append_left _ h)

/-- A byte of a buffer is one of its block. -/
theorem Cr.in_buf {d : Nat} {L : List Blk} {ex : List (Nat × BitVec 64)} (h : Cr rt S σ0 tb R m0 d σ L ex m)
    {c i : Nat} (hb : ∀ b ∈ bufBlk P c, b ∈ L) (hi : i < c) : InBlks (bufBlk P c) (P + BitVec.ofNat 64 i) :=
  ⟨_, mem_buf (by omega), Hrk.inRange_at (h.blkRd (hb _ (mem_buf (by omega)))).2 hi⟩

/-- The first bytes of a buffer that stays are as they were. -/
theorem SameB.bytes {L : List Blk} {m1 : MachineData} {d : Nat} {ex : List (Nat × BitVec 64)} (h : SameB L m m1)
    (hC : Cr rt S σ0 tb R m0 d σ L ex m) {c : Nat} (hb : ∀ b ∈ bufBlk P c, b ∈ L) :
    ∀ i < c, m1.dmem.get? (P + BitVec.ofNat 64 i) = m.dmem.get? (P + BitVec.ofNat 64 i) := fun _ hi ↦
  h _ (let ⟨b, h1, h2⟩ := hC.in_buf hb hi; ⟨b, hb b h1, h2⟩)

omit [Kraken.Labels] in
/-- `PathOrd` is of the path's bytes. -/
theorem pathOrd_eq {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    PathOrd d' p n ↔ PathOrd d p n := by
  have e : ∀ i < n, bt d' (p + BitVec.ofNat 64 i) = bt d (p + BitVec.ofNat 64 i) := fun i hi ↦ by
    unfold bt
    rw [h i hi]
  constructor
  · rintro ⟨i, hi, h1⟩
    exact ⟨i, hi, by rw [← e i hi]; exact h1⟩
  · rintro ⟨i, hi, h1⟩
    exact ⟨i, hi, by rw [e i hi]; exact h1⟩

end

section
variable [Host] {rt : Runtime} {S S' k j : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R B L L' : List Blk}
  {m0 : MachineData} {ex ex' ws : List (Nat × BitVec 64)} {C P E D Q N : BitVec 64} {st : MachineState}

/-! ## The walks -/

omit [Host] in
/-- A word of the frame, as a walk reads it. -/
theorem PV.ld [Kraken.Labels] {d : Nat} {m : MachineData} (h : PV rt S σ0 tb R m0 B ws d C P E D Q N m) {o : Nat}
    {x : BitVec 64} (hx : (o, x) ∈ pW C P E D Q N ws) {Ws Rs : List Blk} {ret : BitVec 64} :
    (Sym.load 0 o 8).eval (cenv m0 Ws Rs m ret) = x :=
  let ⟨_, hC⟩ := h.cr
  hC.fr.load (List.mem_append_left _ hx)

omit [Host] in
theorem cenv_reg [Kraken.Labels] {Ws Rs : List Blk} {m : MachineData} {ret : BitVec 64} (r : Reg64) :
    (Sym.reg r).eval (cenv m0 Ws Rs m ret) = reg m r := rfl

/-- **A walk** from a state that holds the path and the text. -/
theorem PV.step {cuts : List Nat} {i j : Nat} {sizes ro : List Nat} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf}
    (h : PV rt S σ0 tb R m0 B ws 8 C P E D Q N st.data) {w : List Nat} (hww : ∀ q ∈ ws, q.1 ∈ w) (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst sizes ro [(.rsp, .ptr 0 8)] labs kn al bd) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (Ws Rs : List Blk) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true)
    (hro : ro = List.range' (Ws.length + 1) Rs.length)
    (hsz : RegionsOk sizes ((HashSet.fr fsz m0, fsz + 8) :: (Ws ++ Rs))) (hwin : ∀ r ∈ Ws ++ Rs, Win S m0 st.data r)
    (hpw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hap : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2)
    (hl : AllOf (fun p ↦ (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((cenv m0 Ws Rs st.data
      (Host.addrOf (k + j)).toBitVec).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) =
      (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz (Ws.map (·.2)) lim = true)
    (hms : missOk (([24, 32] ++ ([72, 80, 88] ++ w)) ++ pu.map (·.2) ++ [fsz]) lim = true)
    (hin : ∀ w ∈ Ws, ∀ p, InRange w.1 w.2 p → InBlks (pL C P D Q B) p) {Z : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', PLf rt S σ0 tb R m0 B ws C P E D Q N Ws lim
      (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k st.data lf st' → Eventually (step1 Host.exe) Z st') lv) :
    Eventually (step1 Host.exe) Z st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have in2 : ∀ q ∈ (24, C) :: (32, P) :: (vecW 72 D Q N ++ ws), q.1 ∈ [24, 32] ++ ([72, 80, 88] ++ w) :=
      fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · exact List.mem_append_right _ (in72 hww q hq)
  have ms := missOk_in in2 hms
  have keep : ∀ {ex' : List (Nat × BitVec 64)} {lf : Leaf} {st' : MachineState},
      CrLeaf rt S σ0 tb R m0 σ (pL C P D Q B) ex' (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
      ∀ q, InBlks (pL C P D Q B) q → (∀ w ∈ Ws, ¬ InRange w.1 w.2 q) → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun h q hq hw ↦ h.off q (fun hs ↦ zone_off_stack he.pre no_blk hs (hC.body.zone _ hq)) fun n w hn hr ↦ by
      have h1 : (Ws ++ Rs)[n]? = some w := hn
      rcases Nat.lt_or_ge n Ws.length with h2 | h2
      · rw [List.getElem?_append_left h2] at h1
        exact hw w (List.mem_of_getElem? h1)
      · refine absurd ?_ hr
        have h3 := (List.getElem?_eq_some_iff.mp h1).1
        rw [List.length_append] at h3
        show n + 1 ∈ List.range' (Ws.length + 1) Rs.length
        rw [List.mem_range'_1]
        omega
  -- The state with the length that a leaf wrote.
  have wr : ∀ {ex' : List (Nat × BitVec 64)} {lf : Leaf} {st' : MachineState},
      CrLeaf rt S σ0 tb R m0 σ (pL C P D Q B) ex' (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) k lf st' →
      (∀ q ∈ (24, C) :: (32, P) :: (vecW 72 D Q N ++ ws), q ∈ ex') →
      ∀ (d : Nat) (v : Sym) (E' : BitVec 64), lf.S.reg .rsp = some (.ptr 0 (d : Int)) →
        (∀ i < 8, findWrite 0 (40 + i) lf.S.mem = some (v, i)) →
        v.eval (cenv m0 Ws Rs st.data (Host.addrOf (k + j)).toBitVec) = E' → E'.toNat ≤ C.toNat →
          PV rt S σ0 tb R m0 B ws d C P E' D Q N st'.data := fun h hx d v E' h1 h2 h3 h4 ↦ by
    refine ⟨⟨σ, ((h.cr d h1).addW (h.word (o := 40) (by decide) h2 h3)).withFr
      (((h.cr d h1).addW (h.word (o := 40) (by decide) h2 h3)).fr.sub fun q hq ↦ ?_)⟩, h4, hle2, hwk⟩
    simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact List.mem_cons_of_mem _ (hx _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (hx _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (hx _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)))
      simpa only [vecW, List.cons_append, List.nil_append, List.mem_cons] using hq
  have go : ∀ ex', (∀ q ∈ ex', q ∈ pW C P E D Q N ws) → missOk (kept ex') lim = true →
      (∀ q ∈ (24, C) :: (32, P) :: (vecW 72 D Q N ++ ws), q ∈ ex') →
      (missOk [40] lim = true → ∀ q ∈ pW C P E D Q N ws, q ∈ ex') → Eventually (step1 Host.exe) Z st :=
    fun ex' h1 h2 h3 h4 ↦ Cr.step hp hw he hS hC Ws Rs hpc hj hro hsz hwin hpw hap ⟨hC.fr.rsp, trivial⟩ hl hk ha hb lim
      hlim hlo h1 h2 (fun w hw p hp ↦ .inr (hin w hw p hp)) (allOf_of_forall fun lf hlf st' h ↦
        mem_of_allOf cont hlf st' ⟨fun h5 d h6 ↦ ⟨⟨σ, (h.cr d h6).withFr ((h.cr d h6).fr.sub (h4 h5))⟩, hle, hle2, hwk⟩,
          wr h h3, h.hm, h.hc, h.pc,
          fun h7 ↦ h.hm.dmem_eq_ro (wenv_wf he.stk hS (hC.body.stack he.pre no_blk) hwin hpw hap) h7,
          fun h7 o ho h8 ↦ h.hm.sameOutside_within (wenv_wf he.stk hS (hC.body.stack he.pre no_blk) hwin hpw hap)
            (List.all_eq_true.mp hlim lf hlf) _ fun ⟨q, hq, b, sz, hb, g1, g2⟩ ↦ by
              have h9 := List.all_eq_true.mp h7 q hq
              rw [beq_iff_eq] at h9
              rw [h9] at hb
              have hb' : some (HashSet.fr fsz m0, fsz + 8) = some (b, sz) := hb
              cases hb'
              rw [fr_off he.stk hS ho, fr_toNat he.stk hS] at g1 g2
              have := h8 q hq
              omega,
          keep h⟩)
  cases h40 : missOk [40] lim with
  | true =>
    refine go _ (fun _ h ↦ h) (missOk_in (ks := [24, 32, 40] ++ ([72, 80, 88] ++ w)) (in24 hww) ?_)
      (fun q hq ↦ ?_) fun _ _ h ↦ h
    · refine List.all_eq_true.mpr fun o ho ↦ ?_
      by_cases h1 : o = 40
      · exact h1 ▸ List.all_eq_true.mp h40 40 (List.mem_singleton_self _)
      · refine List.all_eq_true.mp hms o ?_
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
        rcases ho with (((h | h | h) | h) | h) | h
        · exact .inl (.inl (.inl (.inl h)))
        · exact .inl (.inl (.inl (.inr h)))
        · exact absurd h h1
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · exact .inr h
    · simp only [vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
      rcases hq with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
  | false =>
    refine go _ (fun q hq ↦ ?_) ms (fun _ h ↦ h) fun h5 ↦ absurd (h40.symm.trans h5) (by decide)
    simp only [pW, vecW, List.cons_append, List.nil_append, List.mem_cons] at hq ⊢
    rcases hq with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- **A walk on the frame.** -/
theorem PV.go0 {cuts : List Nat} {i : Nat} {lv : List Leaf} (h : PV rt S σ0 tb R m0 B ws 8 C P E D Q N st.data)
    (hp : NativeRustcX64.Placed code k) (hw : run code jumpTargets cuts i frameS = some lv) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hpc : st.pc = Host.addrOf (k + i)) (j : Nat) (hj : retsTo j lv = true) (lim : List (Nat × Nat × Nat))
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) (hlo : limOk fsz [] lim = true)
    (hms : missOk (([24, 32] ++ ([72, 80, 88] ++ PerfCores.wk)) ++ pu.map (·.2) ++ [fsz]) lim = true)
    {Z : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', PLf rt S σ0 tb R m0 B ws C P E D Q N [] lim
      (cenv m0 [] [] st.data (Host.addrOf (k + j)).toBitVec) k st.data lf st' → Eventually (step1 Host.exe) Z st') lv) :
    Eventually (step1 Host.exe) Z st :=
  h.step h.wk hp hw he hS [] [] hpc hj rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) trivial
    (fun _ h ↦ nomatch h) trivial trivial lim hlim hlo hms (fun _ h ↦ nomatch h) cont

/-- A walk on the frame where only the words at `w` are kept besides the path and the text. -/
theorem PV.go0' {cuts : List Nat} {i : Nat} {lv : List Leaf} (h : PV rt S σ0 tb R m0 B ws 8 C P E D Q N st.data)
    {w : List Nat} (hww : ∀ q ∈ ws, q.1 ∈ w) (hp : NativeRustcX64.Placed code k) (hw : run code jumpTargets cuts i frameS = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hpc : st.pc = Host.addrOf (k + i)) (j : Nat) (hj : retsTo j lv = true)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true)
    (hms : missOk (([24, 32] ++ ([72, 80, 88] ++ w)) ++ pu.map (·.2) ++ [fsz]) lim = true) {Z : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', PLf rt S σ0 tb R m0 B ws C P E D Q N [] lim
      (cenv m0 [] [] st.data (Host.addrOf (k + j)).toBitVec) k st.data lf st' → Eventually (step1 Host.exe) Z st') lv) :
    Eventually (step1 Host.exe) Z st :=
  h.step hww hp hw he hS [] [] hpc hj rfl ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) trivial
    (fun _ h ↦ nomatch h) trivial trivial lim hlim hlo hms (fun _ h ↦ nomatch h) cont

/-- **A walk that reads one byte** at `a`, the value `s` less `z`. -/
theorem PV.goR {cuts : List Nat} {i : Nat} {s : Sym} {z : Int} {lv : List Leaf}
    (h : PV rt S σ0 tb R m0 B ws 8 C P E D Q N st.data) (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [840, 1] [1] [(.rsp, .ptr 0 8)] [] [] [(s, 1, z)]) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hpc : st.pc = Host.addrOf (k + i)) (j : Nat) (hj : retsTo j lv = true)
    {a : BitVec 64} (ha : InBlks (pL C P D Q B) a)
    (hs : ∀ ret, s.eval (cenv m0 [] [(a, 1)] st.data ret) = a + BitVec.ofInt 64 z) (lim : List (Nat × Nat × Nat))
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) (hlo : limOk fsz [] lim = true)
    (hms : missOk (([24, 32] ++ ([72, 80, 88] ++ PerfCores.wk)) ++ pu.map (·.2) ++ [fsz]) lim = true)
    {Z : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', PLf rt S σ0 tb R m0 B ws C P E D Q N [] lim
      (cenv m0 [] [(a, 1)] st.data (Host.addrOf (k + j)).toBitVec) k st.data lf st' →
        Eventually (step1 Host.exe) Z st') lv) : Eventually (step1 Host.exe) Z st := by
  obtain ⟨σ, hC⟩ := h.cr
  obtain ⟨⟨b, n⟩, hb, hq⟩ := ha
  obtain ⟨i, hi, rfl⟩ := inRange_off hq
  exact h.step h.wk hp hw he hS [] [(b + BitVec.ofNat 64 i, 1)] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr
      subst hr
      exact hC.blkWin he hb (by decide) hi (Nat.lt_trans hi (hC.blk_lt hb))) .nil (fun _ h ↦ nomatch h) trivial
    (fun _ h ↦ nomatch h) ⟨hs _, trivial⟩ trivial lim hlim hlo hms (fun _ h ↦ nomatch h) cont

/-- **A walk that writes the `n` bytes at `o` of the path's buffer.** -/
theorem PV.goW {cuts : List Nat} {i n : Nat} {s : Sym} {z : Int} {lv : List Leaf}
    (h : PV rt S σ0 tb R m0 B ws 8 C P E D Q N st.data) (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (wst [840, n] [] [(.rsp, .ptr 0 8)] [] [] [(s, 1, z)]) = some lv)
    (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) (hpc : st.pc = Host.addrOf (k + i)) (j : Nat) (hj : retsTo j lv = true)
    (h0 : 0 < n) {o : Nat} (ho : o + n ≤ C.toNat)
    (hs : ∀ ret, s.eval (cenv m0 [(P + BitVec.ofNat 64 o, n)] [] st.data ret) =
      P + BitVec.ofNat 64 o + BitVec.ofInt 64 z) (lim : List (Nat × Nat × Nat))
    (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true) (hlo : limOk fsz [n] lim = true)
    (hms : missOk (([24, 32] ++ ([72, 80, 88] ++ PerfCores.wk)) ++ pu.map (·.2) ++ [fsz]) lim = true)
    {Z : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', PLf rt S σ0 tb R m0 B ws C P E D Q N [(P + BitVec.ofNat 64 o, n)] lim
      (cenv m0 [(P + BitVec.ofNat 64 o, n)] [] st.data (Host.addrOf (k + j)).toBitVec) k st.data lf st' →
        Eventually (step1 Host.exe) Z st') lv) : Eventually (step1 Host.exe) Z st := by
  obtain ⟨σ, hC⟩ := h.cr
  have hb : (P, C.toNat) ∈ pL C P D Q B := mem_path _ (mem_buf (by omega))
  have hwin := hC.blkWin he hb h0 ho (by have := C.isLt; omega)
  refine h.step h.wk hp hw he hS [(P + BitVec.ofNat 64 o, n)] [] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.append_nil, List.mem_singleton] at hr
      subst hr
      exact hwin) (List.pairwise_singleton _ _) (fun _ _ _ h ↦ nomatch h) trivial
    (fun _ h ↦ nomatch h) ⟨hs _, trivial⟩ trivial lim hlim hlo hms (fun w hw p hp ↦ ?_) cont
  rw [List.mem_singleton] at hw
  subst hw
  obtain ⟨x, hx, rfl⟩ := inRange_off hp
  exact ⟨_, hb, by rw [addr_add]; exact Hrk.inRange_at (hC.blkRd hb).2 (show o + x < C.toNat by
    have hx : x < n := hx
    omega)⟩

/-- **A walk to a call through a GOT slot.** -/
theorem PV.goS {cuts : List Nat} {i : Nat} {l : Label} {lv : List Leaf}
    (h : PV rt S σ0 tb R m0 B ws 8 C P E D Q N st.data) (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (slotS l) = some lv) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hpc : st.pc = Host.addrOf (k + i)) (hl : l ∈ runtimeSyms ∨ l ∈ topoLibcSyms) (j : Nat) (hj : retsTo j lv = true)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk fsz [] lim = true)
    (hms : missOk (([24, 32] ++ ([72, 80, 88] ++ PerfCores.wk)) ++ pu.map (·.2) ++ [fsz]) lim = true)
    {Z : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', PLf rt S σ0 tb R m0 B ws C P E D Q N [] lim
      (cenv m0 [] [(gotAddr l, 8)] st.data (Host.addrOf (k + j)).toBitVec) k st.data lf st' →
        Eventually (step1 Host.exe) Z st') lv) : Eventually (step1 Host.exe) Z st := by
  obtain ⟨σ, hC⟩ := h.cr
  refine h.step h.wk hp hw he hS [] [(gotAddr l, 8)] hpc hj rfl ⟨rfl, rfl, trivial⟩ (fun r hr ↦ ?_) .nil
    (fun _ h ↦ nomatch h) ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial lim hlim hlo hms (fun _ h ↦ nomatch h) cont
  · rw [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact hl.elim (slot_win he.pre hC.body.at_) fun hl ↦ he.img_win hC.body.kept (slot_img hl) (Nat.succ_pos 7)
  · rw [List.mem_singleton] at hw
    subst hw
    exact hl.elim (slot_known hC.body.at_) fun hl ↦ he.libc_known hC.body hl

/-- **A walk to a stop**: the call `c` for a failed allocation, with the alignment `1`. -/
theorem stop_run {cuts : List Nat} {i j : Nat} {l : Label} {S1 : SState} {cs : List (SBool × Bool)} (c : TopoCall)
    (hc : c.place = (ProverX64V3Clmul.Pool.TopologyPerfCores.code, j, l)) (hy : ∀ m, reg m .rdi ≠ 0 → c.Why m) (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i frameS = some [⟨cs, S1, .call l j⟩]) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S)
    (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data) (hpc : st.pc = Host.addrOf (k + i)) (hl : S1.reg .rdi = some (.lit 1))
    (hlim : ([⟨cs, S1, .call l j⟩].all fun lf : Leaf ↦ writesWithin lf.S [(0, 0, 8)]) = true) :
    Eventually (step1 Host.exe) (TopoOut rt) st :=
  Cr.step0 (j := j) (ex' := []) hp hw he hS hC hpc (by simp [retsTo]) ⟨hC.fr.rsp, trivial⟩ trivial [(0, 0, 8)] hlim rfl
    (fun _ h ↦ nomatch h) (by decide +kernel) ⟨fun st' h ↦ .done _ (.of_call c (by rw [hc]; exact hp) (by rw [hc]; exact h.pc)
      (hy _ (one_ne (h.hm.regs .rdi _ hl)))), trivial⟩

/-- A walk that writes no block leaves all of them. -/
theorem PLf.same0 {lim : List (Nat × Nat × Nat)} {env : Env} {m : MachineData} {lf : Leaf}
    (h : PLf rt S σ0 tb R m0 B ws C P E D Q N [] lim env k m lf st) : SameB (pL C P D Q B) m st.data := fun q hq ↦
  h.keep q hq fun _ h ↦ nomatch h

/-- A walk that writes a part of the path leaves the other blocks. -/
theorem PLf.sameW {lim : List (Nat × Nat × Nat)} {env : Env} {m : MachineData} {lf : Leaf} {o n d : Nat}
    (h : PLf rt S σ0 tb R m0 B ws C P E D Q N [(P + BitVec.ofNat 64 o, n)] lim env k m lf st)
    (hv : PV rt S σ0 tb R m0 B ws d C P E D Q N m) (hn : o + n ≤ C.toNat) :
    SameB (bufBlk Q D.toNat ++ B) m st.data := fun q ⟨b, hb, hq⟩ ↦ by
  obtain ⟨σ, hC⟩ := hv.cr
  refine h.keep q ⟨b, List.mem_append_right _ hb, hq⟩ fun w hw hp ↦ ?_
  rw [List.mem_singleton] at hw
  subst hw
  obtain ⟨x, hx, rfl⟩ := inRange_off hp
  rw [addr_add] at hq
  exact hC.apart2 (tk := bufBlk P C.toNat) (.refl _) (hC.in_buf mem_path (show o + x < C.toNat by
    have hx : x < n := hx
    omega)) ⟨b, hb, hq⟩

/-- The state after a stretch that only reads. -/
theorem PV.kp {d : Nat} {m m' : MachineData} {cl : List Reg64} (h : PV rt S σ0 tb R m0 B ws d C P E D Q N m)
    (hk : Kp cl m m') (hr : cl.contains .rsp = false) : PV rt S σ0 tb R m0 B ws d C P E D Q N m' :=
  let ⟨σ, hC⟩ := h.cr
  ⟨⟨σ, hC.kp hk hr⟩, h.le, h.le2, h.wk⟩

/-! ## The calls -/

/-- **`PathBuf::pop`** of the path. -/
theorem PV.pop (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : PopSpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! popLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 24) :
    Eventually (step1 Host.exe) (fun st' ↦ (Ret k j st st' ∧ SameB (pL C P D Q B) st.data st'.data ∧
      ∃ E', PV rt S σ0 tb R m0 B ws 8 C P E' D Q N st'.data ∧ E'.toNat ≤ E.toNat ∧
        (E'.toNat = E.toNat → ¬ PathOrd st.data.dmem P E.toNat) ∧
        ∀ s, 0 < s → s + 4 ≤ E.toNat → bt st.data.dmem (P + BitVec.ofNat 64 s) = 47 →
          (∀ i, s < i → i < E.toNat → bt st.data.dmem (P + BitVec.ofNat 64 i) ≠ 47) → E'.toNat ≤ s) ∨
              TopoOut rt st') st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hS1 : fsz ≤ S := by omega
  have hc := (hC.bufC (o := 0) (n := E.toNat) he hS mem_path (by omega)).1
  rw [BitVec.add_zero] at hc
  have hO := hC.outOk he hS (o := 24) (n := 24) (by decide) (by decide)
  refine (stop_apply (hs σ P C.toNat E.toNat) hpc.1 ⟨hC.callOk he hS (tk := []) (.refl _), by rw [hdi]; exact hO,
    by rw [hdi]; exact hC.vecAt (fun _ h ↦ List.mem_append_left _ h) hle, hc, fun h0 ↦ ?_⟩).mono
    fun st' hs' ↦ hs'.imp (fun ⟨h1, h2, n', e, hv, hn, h3, h4, _⟩ ↦ ?_) .stop
  · rw [hdi]
    refine apart_of_off (by decide) h0 hO.1.2.1 hc.2.1 fun i hi hq ↦ ?_
    exact hC.offB he hS1 (fun _ h ↦ h) (o := 24) (n := 24) (by decide) i hi
      ⟨_, mem_path _ (mem_buf (by omega)), Nat.lt_of_lt_of_le hq hle⟩
  rw [hdi] at e hv
  obtain ⟨hC1, hk⟩ := hC.callF he hS e h2 (.refl _) (ex' := vecW 72 D Q N ++ ws) [(40, 8)]
    (fun p hp ↦ .inl ⟨_, List.mem_singleton_self _, by rwa [addr_add] at hp⟩) (fun _ h ↦ List.mem_append_right _ h)
    (pcOk_in (in72 hwk) (by decide +kernel))
  obtain ⟨c, E', e1, rfl, e3, hC2⟩ := hC1.withVec hv
  obtain rfl : c = C := BitVec.eq_of_toNat_eq e1
  exact ⟨⟨h1.trans hpc.2, e.post.1.1⟩, hk, E', ⟨⟨σ, hC2⟩, e3, hle2, hwk⟩, hn, h3, h4⟩

/-- **`path.starts_with(q)`** for the `n` bytes at `q`. -/
theorem PV.starts (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : StartsWithSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! startsWithLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = P) (hsi : reg st.data .rsi = E) {q : BitVec 64} {n : Nat} (hdx : reg st.data .rdx = q)
    (hcx : (reg st.data .rcx).toNat = n)
    (hq : ∀ σ, Cr rt S σ0 tb R m0 0 σ (pL C P D Q B) (pW C P E D Q N ws) st.data → CallerBytes σ S' st.data q n) :
    Eventually (step1 Host.exe) (fun st' ↦ (Ret k j st st' ∧ SameB (pL C P D Q B) st.data st'.data ∧
      PV rt S σ0 tb R m0 B ws 8 C P E D Q N st'.data ∧ (reg st'.data .rax).toNat % 2 ^ 8 ≤ 1 ∧
        ((reg st'.data .rax).toNat % 2 ^ 8 = 1 → PathOrd st.data.dmem q n → PathOrd st.data.dmem P E.toNat)) ∨
          TopoOut rt st') st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hc := (hC.bufC (o := 0) (n := E.toNat) he hS mem_path (by omega)).1
  rw [BitVec.add_zero] at hc
  refine (stop_apply (hs σ) hpc.1 ⟨hC.callOk he hS (tk := []) (.refl _), by rw [hdi, hsi]; exact hc,
    by rw [hdx, hcx]; exact hq σ hC⟩).mono fun st' hs' ↦ hs'.imp (fun ⟨h1, h2, e, h3, h4⟩ ↦ ?_) .stop
  rw [hdi, hsi, hdx, hcx] at h4
  obtain ⟨hC1, hk⟩ := hC.callF he hS e h2 (.refl _) [] (fun _ h ↦ h.elim) (fun _ h ↦ h)
    (pcOk_in (in24 hwk) (by decide +kernel))
  exact ⟨⟨h1.trans hpc.2, e.post.1.1⟩, hk, ⟨⟨σ, hC1⟩, hle, hle2, hwk⟩, h3, h4⟩

/-- **`exists(path)`**, its result at `328`. -/
theorem PV.fsExists (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : FsExistsSpec rt S' tb)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! fsExistsLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 328) (hsi : reg st.data .rsi = P)
    (hdx : reg st.data .rdx = E) :
    Eventually (step1 Host.exe) (fun st' ↦ (Ret k j st st' ∧ SameB (pL C P D Q B) st.data st'.data ∧
      PV rt S σ0 tb R m0 B ws 8 C P E D Q N st'.data ∧
        (WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 0 ∨
          (WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 328) 1 1 ∧
            ∃ v : BitVec 64, IoErrOk v ∧ WordAt st'.data.dmem (HashSet.fr fsz m0 + BitVec.ofNat 64 336) 8 v.toNat))) ∨
          TopoOut rt st') st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hc := (hC.bufC (o := 0) (n := E.toNat) he hS mem_path (by omega)).1
  rw [BitVec.add_zero] at hc
  refine (TopoOrOut.call (hs σ) hpc.1 ⟨hC.io he hS (tk := []) (.refl _),
    by rw [hdi]; exact hC.outN he hS (by decide) (by decide), by rw [hsi, hdx]; exact hc⟩).mono
    fun st' hs' ↦ hs'.imp (fun ⟨h1, h2, σ', e, h3⟩ ↦ ?_) id
  rw [hdi] at e h3
  obtain ⟨hC1, hk⟩ := hC.callF he hS e h2 (.refl _) [(328, 16)]
    (fun p hp ↦ hp.imp (fun hp ↦ ⟨_, List.mem_singleton_self _, hp⟩) id) (fun _ h ↦ h)
    (pcOk_in (in24 hwk) (by decide +kernel))
  refine ⟨⟨h1.trans hpc.2, e.post.1.1⟩, hk, ⟨⟨σ', hC1⟩, hle, hle2, hwk⟩,
    h3.imp And.left fun ⟨h3, v, hv, h4⟩ ↦ ⟨h3, v, ?_, ?_⟩⟩
  · refine hv.elim OsErr.ok fun hv ↦ ?_
    unfold IoErrOk
    rw [hv, he.img.2.2.2.2.2.2.1 _ (by simp [topoMessages, nulMsgLabel])]
    decide
  · rwa [addr_add] at h4

/-- **The path grows** by at least `n` bytes. -/
theorem PV.reserve (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : ReserveStdSpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! reserveStdLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 24) (hsi : reg st.data .rsi = E) {n : Nat}
    (hdx : (reg st.data .rdx).toNat = n) (hcx : reg st.data .rcx = 1#64) (hr8 : reg st.data .r8 = 1#64)
    (hlt : C.toNat < E.toNat + n) (hbig : 2 ^ 61 ≤ n → ∃ b ∈ pL C P D Q B, 2 ^ 61 ≤ b.2) :
    Eventually (step1 Host.exe) (fun st' ↦ (Ret k j st st' ∧ SameB (bufBlk Q D.toNat ++ B) st.data st'.data ∧
      ∃ C' P', PV rt S σ0 tb R m0 B ws 8 C' P' E D Q N st'.data ∧ E.toNat + n ≤ C'.toNat ∧
        ∀ i < C.toNat, st'.data.dmem.get? (P' + BitVec.ofNat 64 i) = st.data.dmem.get? (P + BitVec.ofNat 64 i)) ∨
          TopoOut rt st') st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  refine (hC.reserve hs he hS hpc (o := 24) (ex' := (40, E) :: (vecW 72 D Q N ++ ws)) (by decide) hdi (by rw [hsi]) hdx
    hcx hr8 hlt hle hbig (.refl _) (by simp) (by simp) (fun q hq ↦ ?_)
    (pcOk_in (ks := 40 :: ([72, 80, 88] ++ PerfCores.wk)) (fun q hq ↦ ?_) (by decide +kernel))).mono
      fun st' hs' ↦ hs'.imp (fun ⟨h1, h2, σ', C', P', h3, h4, h5, h6⟩ ↦
        ⟨⟨h1, h2⟩, h6, C', P', ⟨⟨σ', h4⟩, by omega, hle2, hwk⟩, h3, h5⟩) id
  · rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · exact List.mem_append_right _ hq
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (in72 hwk q hq)

/-- **`memcpy` into the path's buffer**: `n` bytes, to `o`. -/
theorem PV.cpy (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : MemcpySpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j)) {o n : Nat}
    (h0 : 0 < n) (hn : o + n ≤ C.toNat) (hdi : reg st.data .rdi = P + BitVec.ofNat 64 o)
    (hdx : (reg st.data .rdx).toNat = n)
    (hq : ∀ σ, Cr rt S σ0 tb R m0 0 σ (pL C P D Q B) (pW C P E D Q N ws) st.data →
      CallerBytes σ S' st.data (reg st.data .rsi) n)
    (ho : ∀ i < n, ¬ InBlks (bufBlk P C.toNat) (reg st.data .rsi + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st' ↦ Ret k j st st' ∧ SameB (bufBlk Q D.toNat ++ B) st.data st'.data ∧
      PV rt S σ0 tb R m0 B ws 8 C P E D Q N st'.data) st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hb : bufBlk P C.toNat = [(P, C.toNat)] := ite_eq_right (by omega)
  refine (hC.cpyB hs he hS hpc (a := P) (len := C.toNat) (L' := bufBlk Q D.toNat ++ B) (by rw [← hb]) h0 hn hdi hdx
    (hq σ hC) (fun i hi hp ↦ ho i hi (by rw [hb]; exact inBlks_single.mpr hp))
    (pcOk_in (in24 hwk) (by decide +kernel))).mono fun st' ⟨h1, h2, h3, h4⟩ ↦
      ⟨⟨h1, h2⟩, h4, ⟨⟨σ, by rw [pL, hb]; exact h3⟩, hle, hle2, hwk⟩⟩

/-- **`memcpy` of the path into the frame**, to the piece of `len` bytes at `o`. -/
theorem PV.cpyF (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : MemcpySpec rt S') (he : Ent rt S σ0 tb m0)
    (hS : fsz + S' ≤ S) (hpc : st.pc = Kraken.label! "memcpy" ∧ retOf st.data = Host.addrOf (k + j)) {o len n : Nat}
    (h0 : 0 < n) (hn : n ≤ len) (hE : n ≤ E.toNat) (h8 : 8 ≤ o) (hl : o + len ≤ fsz)
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 o) (hsi : reg st.data .rsi = P)
    (hdx : (reg st.data .rdx).toNat = n)
    (hok : pcOk (([24, 32, 40] ++ ([72, 80, 88] ++ PerfCores.wk)) ++ pu.map (·.2) ++ [fsz]) [(o, len)] = true) :
    Eventually (step1 Host.exe) (fun st' ↦ Ret k j st st' ∧ SameB (pL C P D Q B) st.data st'.data ∧
      PV rt S σ0 tb R m0 B ws 8 C P E D Q N st'.data) st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hc := hC.bufRd (o := 0) (n := n) mem_path (by omega)
  rw [BitVec.add_zero] at hc
  refine (hC.cpyF hs he hS hpc h0 hn h8 hl hdi hdx (fun i hi ↦ ?_) (by rw [hsi]; exact hc.2) (fun _ h ↦ h)
    (pcOk_in (in24 hwk) hok)).mono fun st' ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h4, ⟨⟨σ, h3⟩, hle, hle2, hwk⟩⟩
  rw [hsi]
  obtain ⟨b, h1, h2⟩ := hC.in_buf (P := P) (c := C.toNat) (i := i) mem_path (by omega)
  exact ⟨b, mem_path _ h1, h2⟩

omit [Host] in
/-- The pieces that the setup reads of the image are small. -/
theorem img_lt [Kraken.Labels] {r : BitVec 64 × Nat} (h : r ∈ topoImageReads) : r.2 < 2 ^ 61 := by
  have h1 : ((topoImageOwn ++ topoImageCallees).all fun r ↦ decide (r.2 < 2 ^ 61)) = true := by decide +kernel
  rw [topoImageReads, List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_singleton] at h
  rcases h with (⟨_, -, rfl⟩ | rfl) | ⟨r, hr, rfl⟩
  · exact (by decide : 8 < 2 ^ 61)
  · exact (by decide : 16 < 2 ^ 61)
  · exact of_decide_eq_true (List.all_eq_true.mp h1 r hr)

/-- **`quota_v1`'s closure** with the file name `l`, a constant of `n` bytes without a `/`. -/
theorem PV.quota (h : PV rt S σ0 tb R m0 B ws 0 C P E D Q N st.data) (hs : QuotaReadSpec rt S' tb)
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hpc : st.pc = Kraken.label! quotaReadLabel ∧ retOf st.data = Host.addrOf (k + j))
    (hdi : reg st.data .rdi = HashSet.fr fsz m0 + BitVec.ofNat 64 24)
    (hsi : reg st.data .rsi = HashSet.fr fsz m0 + BitVec.ofNat 64 72) {l : Label} {bs : List UInt8}
    (hdx : reg st.data .rdx = (Kraken.label! l).toBitVec) (hcx : (reg st.data .rcx).toNat = bs.length)
    (hl : (l, bs.length) ∈ topoImageOwn) (h3 : 3 ≤ bs.length) (hb : BytesAt m0.dmem (Kraken.label! l).toBitVec bs)
    (h47 : ∀ b ∈ bs, b ≠ 47) :
    Eventually (step1 Host.exe) (fun st' ↦ (Ret k j st st' ∧ SameB B st.data st'.data ∧
      ∃ C' P' E' D' Q' N', PV rt S σ0 tb R m0 B ws 8 C' P' E' D' Q' N' st'.data ∧
        (E'.toNat ≤ E.toNat ∨ E'.toNat ≤ 1)) ∨ TopoOut rt st') st := by
  obtain ⟨⟨σ, hC⟩, hle, hle2, hwk⟩ := h
  have hS1 : fsz ≤ S := by omega
  have hpm : (pL C P D Q B).Perm ((bufBlk P C.toNat ++ bufBlk Q D.toNat) ++ B) := by rw [List.append_assoc]
  have hr := own_img hl
  have hnw := (he.img.1 _ hr).2.1
  have hnm : ∀ i < bs.length, Named tb ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) := fun _ hi ↦
    .inl ⟨_, hr, Hrk.inRange_at hnw hi⟩
  have hO1 := hC.outN he hS (o := 24) (n := 24) (by decide) (by decide)
  have hO2 := hC.outN he hS (o := 72) (n := 24) (by decide) (by decide)
  have hsb : ∀ p, InBlks (bufBlk P C.toNat ++ bufBlk Q D.toNat) p → InBlks (pL C P D Q B) p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hpm.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  have hap : ∀ o, 8 ≤ o → o + 24 ≤ fsz → Apart (HashSet.fr fsz m0 + BitVec.ofNat 64 o) 24 (Kraken.label! l).toBitVec
      bs.length := fun o h8 ho ↦ by
    refine apart_of_off (by decide) (by omega) (hC.outOk he hS h8 (by omega)).1.2.1 hnw fun i hi hq ↦ ?_
    rw [addr_add] at hq
    exact he.frame_named hS1 (o := o + i) (by omega) (.inl ⟨_, hr, hq⟩)
  refine (TopoOrOut.call (hs σ P C.toNat E.toNat Q D.toNat N.toNat) hpc.1 ⟨hC.io he hS hpm, by rw [hdi]; exact hO1,
    by rw [hdi]; exact hC.offB he hS1 hsb (by decide), by rw [hsi]; exact hO2,
    by rw [hsi]; exact hC.offB he hS1 hsb (by decide), ?_,
    by rw [hdi]; exact hC.vecAt (fun _ h ↦ List.mem_append_left _ h) hle,
    by rw [hsi]; exact hC.vecAt (fun _ h ↦ List.mem_append_right _ (List.mem_append_left _ h)) hle2,
    by rw [hdx, hcx]; exact hC.imgC he hS hr, by rw [hcx]; exact h3, by rw [hcx]; exact img_lt hr, by
      rw [hdx, hcx]
      exact fun i hi hp ↦ he.named_zone (hnm i hi) (hC.body.zone _ (hsb _ hp)),
    by rw [hdi, hdx, hcx]; exact hap 24 (by decide) (by decide),
    by rw [hsi, hdx, hcx]; exact hap 72 (by decide) (by decide),
    by
      rw [hdx, hcx]
      exact fun i hi hp ↦ he.keys.read_static (.inl ⟨_, hr, Hrk.inRange_at hnw hi⟩) (IoG.statics hp), ?_⟩).mono
    fun st' hs' ↦ hs'.imp (fun ⟨h1, h2, σ', p', c1, n1, q', c2, n2, e, hv1, hv2, h4⟩ ↦ ?_) id
  · rw [hdi, hsi]
    have e1 := fr_off he.stk hS1 (o := 24) (by decide)
    have e2 := fr_off he.stk hS1 (o := 72) (by decide)
    unfold Apart
    omega
  · rw [hdx, hcx]
    intro i hi h5
    rw [he.img_get hC.body hr hi, hb i hi] at h5
    exact h47 _ (List.getElem_mem hi) (Option.some.inj h5)
  have hG : ∀ p, QuotaG st.data p → Pc m0 [(24, 24), (72, 24)] p := fun p hp ↦ by
    rw [QuotaG, hdi, hsi] at hp
    rcases hp with hp | hp | hp
    · exact .inl ⟨_, List.mem_cons_self, hp⟩
    · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hp⟩
    · exact .inr hp
  obtain ⟨hC1, hk⟩ := hC.callF he hS e h2 hpm [(24, 24), (72, 24)] hG (ex' := ws)
    (fun _ h ↦ List.mem_append_right _ (List.mem_append_right _ h)) (pcOk_in hwk (by decide +kernel))
  rw [hdi] at hv1
  rw [hsi] at hv2
  obtain ⟨D', N', rfl, rfl, e3, hC2⟩ := hC1.withVec hv2
  obtain ⟨C', E', rfl, rfl, e6, hC3⟩ := hC2.withVec hv1
  exact ⟨⟨h1.trans hpc.2, e.post.1.1⟩, hk, C', p', E', D', q', N',
    ⟨⟨σ', hC3.reorder (by rw [List.append_assoc])⟩, e6, e3, hwk⟩, h4.imp And.left id⟩

/-! ## Values -/

omit [Host] in
/-- A capacity's test. -/
theorem cap_zero [Kraken.Labels] {env : Env} {a : Sym} {x : BitVec 64} (h : a.eval env = x) :
    (SBool.cmp .eq .W64 a (.lit 0)).eval env = decide (x.toNat = 0) := by
  rw [eq64, h]
  exact decide_eq_decide.mpr ⟨fun h ↦ by rw [h]; rfl, fun h ↦ BitVec.eq_of_toNat_eq h⟩

omit [Host] in
/-- A `bool` in AL that is not `0` is `1`. -/
theorem al_one [Kraken.Labels] {env : Env} {a : Sym}
    (h : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env = false) (hb : (a.eval env).toNat % 2 ^ 8 ≤ 1) :
    (a.eval env).toNat % 2 ^ 8 = 1 := by
  refine Nat.le_antisymm hb (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  have e : low .W8 (a.eval env) = 0 := BitVec.eq_of_toNat_eq (by rw [toNat_low]; exact h0)
  have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (a.eval env) (a.eval env)) (BitVec.ofNat 64 0) = false := h
  simp only [BinOp.apply, e] at h1
  revert h1
  decide

omit [Host] in
/-- A test with a flag that is `0`. -/
theorem and_flag [Kraken.Labels] {env : Env} {a x s : Sym} (h : s.eval env = BitVec.ofNat 64 0) :
    (SBool.cmp .eq .W8 (.bin .and .W8 a (.bin .merge .W8 x s)) (.lit 0)).eval env = true := by
  have e : low .W8 (BinOp.apply .merge .W8 (x.eval env) (s.eval env)) = 0 := by
    rw [h]
    exact (setWidth_replaceLow (x.eval env) _).trans rfl
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (a.eval env) (BinOp.apply .merge .W8 (x.eval env) (s.eval env)))
    (BitVec.ofNat 64 0) = true
  generalize BinOp.apply .merge .W8 (x.eval env) (s.eval env) = y at e ⊢
  simp only [BinOp.apply, e, CmpOp.apply, beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, toNat_ext, BitVec.toNat_and]
  simp

omit [Host] in
/-- A test with a flag that is `1`. -/
theorem or_flag [Kraken.Labels] {env : Env} {a x s : Sym} (h : s.eval env = BitVec.ofNat 64 1) :
    (SBool.cmp .eq .W8 (.bin .or .W8 a (.bin .merge .W8 x s)) (.lit 0)).eval env = false := by
  have e : low .W8 (BinOp.apply .merge .W8 (x.eval env) (s.eval env)) = low .W8 (BitVec.ofNat 64 1) := by
    rw [h]
    exact setWidth_replaceLow (x.eval env) _
  show CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (a.eval env) (BinOp.apply .merge .W8 (x.eval env) (s.eval env)))
    (BitVec.ofNat 64 0) = false
  generalize BinOp.apply .merge .W8 (x.eval env) (s.eval env) = y at e ⊢
  simp only [BinOp.apply, e, CmpOp.apply, beq_eq_false_iff_ne, ne_eq]
  intro h1
  have h2 := congrArg BitVec.toNat h1
  rw [toNat_low, toNat_ext, BitVec.toNat_or] at h2
  have h3 : 1 ≤ (low .W8 (a.eval env)).toNat ||| 1 := Nat.right_le_or
  have h4 : (low .W8 (a.eval env)).toNat ||| 1 < 2 ^ 8 := Nat.or_lt_two_pow (BitVec.isLt _) (by decide)
  have h5 : ((low .W8 (a.eval env)).toNat ||| 1) % 2 ^ 8 = 0 := h2
  omega

omit [Host] in
/-- Two words whose high halves are `0`. -/
theorem high_zero [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 a b) (.lit 32)) (.lit 0)).eval env = true) :
    (a.eval env).toNat < 2 ^ 32 ∧ (b.eval env).toNat < 2 ^ 32 := by
  have h1 := of_decide_eq_true (eq64.symm.trans h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at h1
  rw [show shiftCount .W64 (BitVec.ofNat 64 32) = 32 by decide] at h1
  have h2 : ((a.eval env ||| b.eval env) >>> 32).toNat = 0 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at h2
  have h3 : (a.eval env).toNat ||| (b.eval env).toNat < 2 ^ 32 := by omega
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h3, Nat.lt_of_le_of_lt Nat.right_le_or h3⟩

omit [Host] in
/-- The low half of a nonzero word whose high half is `0`. -/
theorem low32_ne {x : BitVec 64} (h : x.toNat < 2 ^ 32) (h0 : x ≠ 0) : low .W32 x ≠ 0 := fun h1 ↦ h0 (by
  have h2 := congrArg BitVec.toNat h1
  rw [toNat_low, Nat.mod_eq_of_lt h] at h2
  exact BitVec.eq_of_toNat_eq h2)

/-! ## The end -/

/-- **A buffer freed if it has a block**: the walk's condition `c` is that it has none. The walk is at directive `j'`
if it has none, and returns to `j` from `free`. -/
theorem Cr.freeIf {cuts : List Nat} {i j' : Nat} {c : SBool} {S1 S2 : SState} {v : Sym} (hp : NativeRustcX64.Placed code k)
    (hw : run code jumpTargets cuts i (slotS "free") =
      some [⟨[(c, true)], S1, .at j'⟩, ⟨[(c, false)], S2, .call "free" j⟩])
    (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hC : Cr rt S σ0 tb R m0 8 σ L ex st.data)
    (hpc : st.pc = Host.addrOf (k + i)) {p : BitVec 64} {cap : Nat} (hL : L.Perm (bufBlk p cap ++ L'))
    (hc : ∀ ret, c.eval (cenv m0 [] [(gotAddr "free", 8)] st.data ret) = decide (cap = 0))
    (hv : ∀ ret, v.eval (cenv m0 [] [(gotAddr "free", 8)] st.data ret) = p)
    (r1 : S1.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
    (r2 : S2.reg .rsp = some (.ptr 0 ((0 : Nat) : Int))) (r3 : S2.reg .rdi = some v) (cl : List Reg64)
    (hcl : (cl.all fun r ↦ calleeSaved r && decide (S1.reg r = some (.reg r)) &&
      decide (S2.reg r = some (.reg r))) = true)
    (hlim : ([⟨[(c, true)], S1, .at j'⟩, ⟨[(c, false)], S2, .call "free" j⟩].all fun lf : Leaf ↦
      writesWithin lf.S [(0, 0, 8)]) = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk (kept ex') [(0, 0, 8)] = true)
    (hks : keptOk ex' = true) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j') ∨ st'.pc = Host.addrOf (k + j)) ∧
      (∃ σ', Cr rt S σ0 tb R m0 8 σ' L' ex' st'.data) ∧ (∀ r ∈ cl, reg st'.data r = reg st.data r) ∧
      SameB L' st.data st'.data) st := by
  have hin : ∀ {q : BitVec 64}, InBlks L' q → InBlks L q := fun ⟨b, h1, h2⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_right _ h1), h2⟩
  have hr : ∀ r ∈ cl, calleeSaved r = true ∧ S1.reg r = some (.reg r) ∧ S2.reg r = some (.reg r) := fun r hr ↦ by
    have := List.all_eq_true.mp hcl r hr
    simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using this
  refine Cr.slot (j := j) hp hw he (by omega) hC (.inl (by simp [runtimeSyms])) hpc (by simp [retsTo]) [(0, 0, 8)] hlim
    rfl hsub hms ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · have h0 : cap = 0 := of_decide_eq_true ((hc _).symm.trans h.hc.1)
    subst h0
    exact .done _ ⟨.inl h.pc, ⟨σ, (h.cr 8 r1).reorder hL⟩, fun r hx ↦ h.hm.regs r _ (hr r hx).2.1, fun q hq ↦
      h.keepsL he hC (hin hq)⟩
  · have h0 : cap ≠ 0 := of_decide_eq_false ((hc _).symm.trans h.hc.1)
    have hb : bufBlk p cap = [(p, cap)] := ite_eq_right h0
    refine ((h.cr 0 r2).free hfr he hS h.pc ((h.hm.rg .rdi _ r3).trans (hv _)) (n := cap) (L' := L') (hb ▸ hL)
      hks).mono fun st2 ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨.inr h1, h2, fun r hx ↦ (h3 r (hr r hx).1).trans (h.hm.regs r _ (hr r
        hx).2.2), fun q ⟨b, hx, hq⟩ ↦ (h4 b hx q hq).trans (h.keepsL he hC (hin ⟨b, hx, hq⟩))⟩

/-- **The end**: the cgroup's path is freed. -/
theorem close_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {cb pb cg ag : BitVec 64} (hC : Cr rt S σ0 tb R m0 8 σ (endB cb pb cg ag) (endW cb pb cg ag) st.data)
    (hpc : st.pc = Host.addrOf (k + 2362)) : Eventually (step1 Host.exe) (QuotaEnd rt S k σ0 tb R m0) st := by
  have hS1 : fsz ≤ S := by omega
  have hcap : ∀ ret, (Sym.load 0 48 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data ret) = cg := fun ret ↦
    hC.fr.load (List.mem_append_left _ (by simp))
  have hptr : ∀ ret, (Sym.load 0 104 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data ret) = ag := fun ret ↦
    hC.fr.load (List.mem_append_left _ (by simp))
  have hL : (endB cb pb cg ag).Perm (bufBlk ag cg.toNat ++ bufBlk pb cb.toNat) := List.perm_append_comm
  refine Cr.slot (j := 2367) (ex' := [(112, cb), (120, pb)]) hp w2362 he hS1 hC (.inl (by simp [runtimeSyms])) hpc
    (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (by simp) (miss_of [112, 120] rfl (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · have h0 : cg = 0 := (hcap _).symm.trans (of_decide_eq_true (eq64.symm.trans h.hc.1))
    have hC1 := (h.cr 8 rfl).reorder hL
    rw [show bufBlk ag cg.toNat = [] from ite_eq_left (by rw [h0]; rfl)] at hC1
    exact .done _ (.inl ⟨cb, pb, h.pc, σ, hC1⟩)
  · have h0 : cg ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans h.hc.1) ((hcap _).trans h0)
    have hb : bufBlk ag cg.toNat = [(ag, cg.toNat)] := ite_eq_right fun h1 ↦ h0 (BitVec.eq_of_toNat_eq h1)
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.rg .rdi _ rfl).trans (hptr _)) (n := cg.toNat)
      (L' := bufBlk pb cb.toNat) (hb ▸ hL) (keptOk_of [112, 120] rfl (by decide +kernel)))
      fun st2 ⟨⟨g1, σ', hC2⟩, _⟩ ↦ ?_
    exact Cr.step0 (j := 0) (ex' := [(112, cb), (120, pb)]) hp w2367 he hS1 hC2 g1 (by decide +kernel)
      ⟨hC2.fr.rsp, trivial⟩ trivial [] (by decide +kernel) rfl (fun _ h ↦ h)
      (miss_of [112, 120] rfl (by decide +kernel))
      ⟨fun st3 h3 ↦ .done _ (.inl ⟨cb, pb, h3.pc, σ', h3.cr 8 rfl⟩), trivial⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
