module

public import ProverAsm.Witness.X64.FromCommitted.Quiet
public import ProverAsm.Runtime.X64.DispSite.Rt
public import ProverAsm.Runtime.X64.HeapTrack
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# A function of WHIR that dispatches: its entry, and a point of its code against it (x86-64)

- `Fn`, `Fn.Ok`: a call of such a function, and what each contract of one asks at the entry. `Ok.reg`: a byte of an argument; `Ok.used`: a byte that the pool reads or its threads write.
- `Since`: the runtime, the pool and memory at a later point; `X` are the bytes that the function writes besides its stack and its blocks. `Since.step`: after more code; `Since.quiet`: after code
  that only writes.
- `Before`: a point with no dispatch before it.
-/

namespace ProverX64V3Clmul.Whir.FnDisp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.X64.FromCommitted (QuietStep PoolByte)

@[expose] public section

/-- **A call of a function that dispatches**: the runtime, `S` bytes of stack, the runtime's state, the pool and the workers' scratches, the entry `m`; the regions that the call writes (`rw`) and those that it
only reads (`ro`). -/
structure Fn where
  rt : Runtime
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  m : MachineData
  rw : List (BitVec 64 × Nat)
  ro : List (BitVec 64 × Nat)

variable [Kraken.Labels]

/-- **What the call finds.** -/
structure Fn.Ok (c : Fn) : Prop where
  rt : RtPre c.rt c.S c.σ c.m
  rule : CallRule c.m
  ready : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m.dmem
  apart : RegionsRo c.σ c.m c.S c.rw c.ro
  scratches : ScratchPre c.T c.sc (c.rw ++ c.ro)
  shared : SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc (c.rw ++ c.ro) c.m c.ro
  stack : ∀ p, InRegions (c.sc.regions c.T) p → ¬ scratchRet c.m c.S p
  gpc : NoWrap (addrOf globalPanicCountLabel) 8

/-- What the pool reads, and what its threads write, at the entry. -/
def Fn.Used (c : Fn) (q : BitVec 64) : Prop := DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q

/-- **What a dispatch may write besides its stack.** -/
def Fn.Disp (c : Fn) (q : BitVec 64) : Prop :=
  c.σ.own q ∨ (c.m.dmem.get? q).isNone ∨ (PoolMem c.pool c.wp c.T c.m.dmem q ∨ 2 ≤ c.T ∧ LateMem c.σ c.T c.sc.tbs q) ∨
    ScratchFree c.σ c.T c.sc.tbs c.sc.off c.sc.lines c.m.dmem q

/-- What the runtime could change at the entry. -/
abbrev Fn.Rt (c : Fn) : BitVec 64 → Prop := RtMem c.σ c.T c.sc.lines c.m.dmem

/-- **A point of the code against the entry**, with the runtime at `σ1` and the workers' lines at `l`. -/
structure Since (c : Fn) (σ1 : RtState) (l : Nat → BitVec 64 × Nat) (s : MachineData) (X : BitVec 64 → Prop) : Prop where
  rt : DispatchRt c.rt c.σ σ1 c.pool c.wp c.cell c.T c.sc [] l c.m s
  kept : KeptOff c.Rt c.m.dmem s.dmem
  same : SameOutside c.m.dmem s.dmem fun q ↦ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m q ∨ X q

/-- **A point with no dispatch before it.** -/
structure Before (c : Fn) (σ1 : RtState) (s : MachineData) (X : BitVec 64 → Prop) : Prop where
  since : Since c σ1 c.sc.lines s X
  quiet : SameOutside c.m.dmem s.dmem fun q ↦ scratchRet c.m c.S q ∨ c.σ.own q ∨ (c.m.dmem.get? q).isNone ∨ X q

end

public section

variable [Kraken.Labels] {c : Fn} {q : BitVec 64}

omit [Kraken.Labels] in
theorem off_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i := exists_off (b := (a, n)) h

omit [Kraken.Labels] in
theorem inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  obtain ⟨i, hi, rfl⟩ := off_of_inRange h
  obtain rfl : i = 0 := by omega
  exact BitVec.add_zero a

/-- A stack byte by its number. -/
theorem Fn.Ok.stk (h : c.Ok) : scratchRet c.m c.S q ↔ (rspOf c.m).toNat - c.S ≤ q.toNat ∧ q.toNat < (rspOf c.m).toNat + 8 := by
  obtain ⟨h1, h2, -⟩ := h.rt.1
  have e : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [e]; omega), e]
  omega

/-- **A byte of an argument.** -/
theorem Fn.Ok.reg (h : c.Ok) {r : BitVec 64 × Nat} (hr : r ∈ c.rw ++ c.ro) (hq : InRange r.1 r.2 q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ c.Used q := by
  obtain ⟨⟨hnw, hap⟩, ho, hg⟩ := h.apart.entry hr
  have hin : InRegions (c.rw ++ c.ro) q := ⟨r, hr, hq⟩
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hq
  refine ⟨fun hs ↦ ?_, ho i hi, fun l hl j hj hx ↦ hg l hl j hj ?_, fun hx ↦ h.scratches _ hx hin, fun hx ↦ ?_⟩
  · obtain ⟨h1, h2, -⟩ := h.rt.1
    have e : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    have hs := h.stk.1 hs
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [Sym.inRange_iff (by omega)] at hq
    rw [e] at hap
    omega
  · rw [inRange_one hx]; exact hq
  · obtain ⟨r', hr', hx'⟩ := hin
    exact (h.shared.2.2.2.1 _ hx).2.2.2 ⟨r', List.mem_append_right _ hr', hx'⟩

/-- **A byte that the pool reads or that its threads write.** -/
theorem Fn.Ok.used (h : c.Ok) (hq : c.Used q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRegions (c.rw ++ c.ro) q ∧ (c.m.dmem.get? q).isSome := by
  obtain ⟨h1, h2, h3, h4⟩ := h.shared.2.2.2.1 _ hq
  refine ⟨h1, h2, h3, fun ⟨r, hr, hx⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hx⟩, fun ⟨r, hr, hx⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hx⟩, ?_⟩
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact PoolReady.reads_mapped h.ready (.inl hq)
  · have hl := ((h.ready.1.2.2.2.2.2.2.1 hT).2.2.1 i hi ho).1
    exact LocalJob.mapped_at (h.rt.2.2.1.2.2 _ hl).1 hq
  · exact ((h.ready.1.2.2.2.1 i hi).2.2.2.2.2.1 q (.inl hq)).1
  · exact (h.shared.2.2.2.2.2 hT).1 q (.inl hq)

/-- **A word that the threads' code only reads.** -/
theorem Fn.Ok.threadRo (h : c.Ok) (hT : 2 ≤ c.T) (hq : ThreadRo q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ (c.m.dmem.get? q).isSome ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRegions c.rw q ∧ ¬ PoolMem c.pool c.wp c.T c.m.dmem q ∧
      ¬ LateMem c.σ c.T c.sc.tbs q := by
  obtain ⟨h1, h2, -, h4, h5⟩ := h.shared.2.2.2.2.1 hT q hq
  exact ⟨h1, h2, (h.shared.2.2.2.2.2 hT).1 q (.inr hq), h4,
    fun ⟨r, hr, hx⟩ ↦ h.apart.not_ro hr hx (h5 r (List.mem_append_left _ hr) hx), (h.ready.2.2.2.1 hT).2.2 q hq⟩

/-- No byte is in a region that the call writes and in one that it only reads. -/
theorem Fn.Ok.rw_ro (h : c.Ok) {r t : BitVec 64 × Nat} (hr : r ∈ c.rw) (ht : t ∈ c.ro) (hq : InRange r.1 r.2 q) : ¬ InRange t.1 t.2 q := h.apart.not_shared hr ht hq

/-- What the runtime could change is nothing of the pool's. -/
theorem Fn.Ok.rt_used (h : c.Ok) (hq : c.Rt q) : ¬ c.Used q := fun hx ↦ by
  obtain ⟨-, h2, -, h4, -, h6⟩ := h.used hx
  rcases hq with hy | hy | ⟨i, hi, hy⟩
  · exact h2 hy
  · exact not_none_of_some h6 hy
  · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hy⟩

theorem rt_disp (h : c.Rt q) : c.Disp q :=
  h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun ⟨i, hi, h⟩ ↦ .inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))

/-- A mapped byte that is none of the runtime's or the pool's and in no scratch is none of them. -/
theorem not_disp (h1 : ¬ c.σ.own q) (h2 : (c.m.dmem.get? q).isSome) (h3 : ¬ c.Used q) (h4 : ¬ InRegions (c.sc.regions c.T) q) : ¬ c.Disp q := by
  rintro (hx | hx | (hx | ⟨hT, hx | ⟨i, h0, hi, hx⟩⟩) | ⟨i, hi, hx | hx⟩ | hx | hx)
  · exact h1 hx
  · exact not_none_of_some h2 hx
  · exact h3 (.inl (.inl hx))
  · exact h3 (.inr (.inr ⟨hT, hx⟩))
  · exact h3 (.inr (.inl ⟨i, hi, .inr hx⟩))
  · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hx⟩
  · exact h4 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  · exact h1 hx
  · exact not_none_of_some h2 hx

theorem Fn.Ok.stk_disp (h : c.Ok) (hq : scratchRet c.m c.S q) : ¬ c.Disp q := by
  obtain ⟨j, hj, e⟩ := off_of_inRange hq
  exact not_disp (h.rt.2.2.2.1 _ hq) (by rw [e]; exact h.rt.1.2.2 j hj) (fun hx ↦ (h.used hx).1 hq) fun hx ↦ h.stack _ hx hq

theorem Fn.Ok.reg_disp (h : c.Ok) {r : BitVec 64 × Nat} (hr : r ∈ c.rw ++ c.ro) (hq : InRange r.1 r.2 q) (hm : (c.m.dmem.get? q).isSome) : ¬ c.Disp q := by
  obtain ⟨-, h2, -, h4, h5⟩ := h.reg hr hq
  exact not_disp h2 hm h5 h4

theorem Fn.Ok.stk_got (h : c.Ok) (hq : scratchRet c.m c.S q) : GotApart q 1 := fun l hl i hi hx ↦
  h.rt.2.2.2.2.2 l hl i hi (by rw [inRange_one hx]; exact hq)

section
variable {σ1 σ2 : RtState} {l l2 : Nat → BitVec 64 × Nat} {s e : MachineData} {X Y : BitVec 64 → Prop}

theorem Since.mono (P : Since c σ1 l s X) (h : ∀ q, X q → Y q) : Since c σ1 l s Y := ⟨P.rt, P.kept, fun q hq ↦ P.same q fun hx ↦ hq (hx.imp_right (h q))⟩

/-- **What the runtime could change at the point**, it could at the entry. -/
theorem Since.rtMem (P : Since c σ1 l s X) (h : RtMem σ1 c.T l s.dmem q) : c.Rt q :=
  (rtMem_trans P.rt (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) h).elim id fun ⟨_, hb, _⟩ ↦ (nomatch hb)

/-- A block that is new since the entry. -/
theorem Since.new (P : Since c σ1 l s X) {b : BitVec 64 × Nat} (hb : b ∈ σ1.live) (hn : b ∉ c.σ.live) (h : InRange b.1 b.2 q) : c.Rt q :=
  (P.rt.2.2.2.2.2.1 b hb hn q h).elim id fun ⟨_, hb, _⟩ ↦ (nomatch hb)

/-- **What a dispatch from the point may write**: its stack, and what the function's dispatches may. -/
theorem Since.disp (P : Since c σ1 l s X) {S1 : Nat} (h : DispatchMem S1 σ1 c.pool c.wp c.T { c.sc with lines := l } s q) : scratch s S1 q ∨ c.Disp q := by
  have thr := P.rt.2.2.2.2.2.2.2
  rcases h with h | h | h | (h | ⟨hT, h⟩) | h
  · exact .inl h
  · exact .inr (rt_disp (P.rtMem (.inl h)))
  · exact .inr (rt_disp (P.rtMem (.inr (.inl h))))
  · rcases P.rt.2.2.2.1 q h with h' | ⟨i, h0, hi, hx⟩
    · exact .inr (.inr (.inr (.inl (.inl h'))))
    · exact .inr (.inr (.inr (.inl (.inr ⟨h.1, .inl (.inl ⟨i, h0, hi, .inl hx⟩)⟩))))
  · refine .inr (.inr (.inr (.inl (.inr ⟨hT, h.imp_left fun h ↦ h.imp_left fun ⟨i, h0, hi, hx⟩ ↦ ⟨i, h0, hi, hx.imp_left fun hx ↦ ?_⟩⟩))))
    rw [← thr.2]; exact hx
  · rcases h with ⟨i, hi, h | h⟩ | h | h
    · exact .inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl h⟩))))
    · exact .inr (rt_disp (P.rtMem (.inr (.inr ⟨i, hi, h⟩))))
    · exact .inr (rt_disp (P.rtMem (.inl h)))
    · exact .inr (rt_disp (P.rtMem (.inr (.inl h))))

/-- **After more code**, which may dispatch. -/
theorem Since.step (P : Since c σ1 l s X) (hc : c.Ok) (h : DispatchRt c.rt σ1 σ2 c.pool c.wp c.cell c.T { c.sc with lines := l } [] l2 s e)
    (hk : KeptOff (RtMem σ1 c.T l s.dmem) s.dmem e.dmem) {S1 : Nat} (hst : ∀ q, scratch s S1 q → scratch c.m c.S q)
    (hs : SameOutside s.dmem e.dmem fun q ↦ DispatchMem S1 σ1 c.pool c.wp c.T { c.sc with lines := l } s q ∨ X q ∨ c.Rt q ∨ scratch c.m c.S q) : Since c σ2 l2 e X := by
  refine ⟨P.rt.trans h (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) ⟨hc.rt.2.1, hc.rt.2.2.1, hc.rt.2.2.2.2.1⟩ hc.ready fun _ h ↦ (nomatch h), fun q hq hm ↦ ?_, fun q hq ↦ ?_⟩
  · exact hk q (fun hx ↦ hq (P.rtMem hx)) (P.kept q hq hm)
  · refine (hs q fun hx ↦ hq ?_).trans (P.same q hq)
    rcases hx with hx | hx | hx | hx
    · exact .inl ((P.disp hx).imp_left (hst q))
    · exact .inr hx
    · exact .inl (.inr (rt_disp hx))
    · exact .inl (.inl hx)

/-- A byte that no dispatch of the function writes is off the runtime. -/
theorem Since.off (P : Since c σ1 l s X) (hn : ¬ c.Disp q) (hg : GotApart q 1) : OffRt σ1 c.T c.sc.tbs c.sc.off l q :=
  ⟨fun ho ↦ hn (rt_disp (P.rtMem (.inl ho))), hg, fun i hi hx ↦ hx.elim (fun hx ↦ hn (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩)))))
    fun hx ↦ hn (rt_disp (P.rtMem (.inr (.inr ⟨i, hi, hx⟩))))⟩

/-- Such a byte is as mapped as at the entry. -/
theorem Since.mapped (P : Since c σ1 l s X) (hn : ¬ c.Disp q) (hm : (c.m.dmem.get? q).isSome) : (s.dmem.get? q).isSome := P.kept q (fun hx ↦ hn (rt_disp hx)) hm

/-- **A byte of a block that is no worker's line** is off the runtime. -/
theorem Since.block (P : Since c σ1 l s X) {b : BitVec 64 × Nat} (hb : b ∈ σ1.live) (hl : ∀ i < c.T, b ≠ lineBlock (l i)) (hq : InRange b.1 b.2 q) :
    OffRt σ1 c.T c.sc.tbs c.sc.off l q ∧ (s.dmem.get? q).isSome := by
  have hla := P.rt.1.2.1
  have htls := P.rt.2.2.1.1.2.2.2.1
  refine ⟨⟨?_, fun x hx i hi hy ↦ ?_, fun i hi hx ↦ ?_⟩, LocalJob.mapped_at (hla.2.2 b hb).1 hq⟩
  · obtain ⟨j, hj, rfl⟩ := off_of_inRange hq
    exact hla.1 b hb j hj
  · exact P.rt.1.2.2.2.1 b hb x hx i hi (by rw [inRange_one hy]; exact hq)
  · obtain ⟨-, k2, -, -, -, -, k7⟩ := htls i hi
    rcases hx with hx | hx
    · exact k7 q (.inl hx) b hb hq
    · have hj : 0 < (l i).2 := by
        unfold InRange at hx
        have hx : 0 < (lineBlock (l i)).2 := by omega
        unfold lineBlock lineBytes at hx
        exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
      exact live_not_both hla hb (k2 hj) (hl i hi) hq hx

/-- **What the pool has and reads at a later point**, it had at the entry, or its threads. -/
theorem Since.pool (P : Since c σ1 l s X) (h : PoolMem c.pool c.wp c.T s.dmem q ∨ PoolFixed c.T c.wp c.cell q) : c.Used q := by
  rcases h with h | (h | h | h) | h | ⟨hT, h⟩
  · rcases P.rt.2.2.2.1 q h with h' | ⟨i, h0, hi, hx⟩
    · exact .inl (.inl h')
    · exact .inr (.inr ⟨h.1, .inl ⟨i, h0, hi, .inl hx⟩⟩)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · refine .inl (.inl ⟨hT, .inr (.inl ?_)⟩)
    have : workerBytes ≤ workerBytes * c.T := Nat.le_mul_of_pos_right _ (by omega)
    unfold InRange at *
    omega

/-- A byte of the pool's, of a worker's cell or number. -/
theorem Since.poolByte (P : Since c σ1 l s X) (hc : c.Ok) (h : PoolByte c.T c.pool c.wp c.cell { c.sc with lines := l } s.dmem q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.Rt q ∧ ¬ InRegions (c.rw ++ c.ro) q := by
  have hu : ∀ {q}, c.Used q → ¬ scratchRet c.m c.S q ∧ ¬ c.Rt q ∧ ¬ InRegions (c.rw ++ c.ro) q := fun h ↦
    ⟨(hc.used h).1, fun hx ↦ hc.rt_used hx h, (hc.used h).2.2.2.2.1⟩
  rcases h with h | h | ⟨i, hi, h⟩ | ⟨i, -, hi, h⟩
  · exact hu (P.pool (.inl h))
  · exact hu (P.pool (.inr h))
  · have hr : InRegions (c.sc.regions c.T) q := ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
    obtain ⟨k1, -, -, k4, -, -, k7⟩ := hc.ready.1.2.2.2.1 i hi
    have hm : (c.m.dmem.get? q).isSome := LocalJob.mapped_at k1.2.2.2.2.2.2.2.2.1 h
    refine ⟨hc.stack q hr, fun hx ↦ ?_, hc.scratches q hr⟩
    rcases hx with hx | hx | ⟨j, hj, hx⟩
    · exact (k4 q h).1 hx
    · exact not_none_of_some hm hx
    · have hpos : 0 < (c.sc.lines j).2 := by
        unfold InRange at hx
        have hx : 0 < (lineBlock (c.sc.lines j)).2 := by omega
        unfold lineBlock lineBytes at hx
        exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
      exact k7 q (.inl h) _ ((hc.ready.1.2.2.2.1 j hj).2.1 hpos) hx
  · exact hu (.inr (.inl ⟨i, hi, .inr h⟩))

/-- **After code that only writes `W`**: its stack, `X`, and blocks that are new since the entry. -/
theorem Since.quiet (P : Since c σ1 l s X) (hc : c.Ok) {W : BitVec 64 → Prop} (hs : SameOutside s.dmem e.dmem W) (hk : Kept s.dmem e.dmem)
    (hX : ∀ q, X q → InRegions c.rw q ∧ (c.m.dmem.get? q).isSome)
    (hW : ∀ q, W q → scratch c.m c.S q ∨ X q ∨ ∃ b ∈ σ1.live, b ∉ c.σ.live ∧ (∀ i < c.T, b ≠ lineBlock (l i)) ∧ InRange b.1 b.2 q) : Since c σ1 l e X := by
  have cls : ∀ {q}, W q → ¬ σ1.own q ∧ GotApart q 1 ∧ ¬ PoolByte c.T c.pool c.wp c.cell { c.sc with lines := l } s.dmem q := fun {q} hq ↦ by
    rcases hW q hq with h | h | ⟨b, hb, hn, hl, h⟩
    · have h := LibcWitness.scratch_scratchRet h
      have := P.off (hc.stk_disp h) (hc.stk_got h)
      exact ⟨this.1, this.2.1, fun hx ↦ (P.poolByte hc hx).1 h⟩
    · obtain ⟨⟨r, hr, hx⟩, hm⟩ := hX q h
      have hr' : r ∈ c.rw ++ c.ro := List.mem_append_left _ hr
      have := P.off (hc.reg_disp hr' hx hm) (hc.reg hr' hx).2.2.1
      exact ⟨this.1, this.2.1, fun hx' ↦ (P.poolByte hc hx').2.2 ⟨r, hr', hx⟩⟩
    · have := (P.block hb hl h).1
      exact ⟨this.1, this.2.1, fun hx ↦ (P.poolByte hc hx).2.1 (P.new hb hn h)⟩
  have hrt := P.rt.1
  have q1 : QuietStep c.rt c.T c.pool c.wp c.cell { c.sc with lines := l } [] σ1 σ1 s.dmem e.dmem :=
    ⟨⟨c.rt.inv_frame σ1 _ _ hrt.1 fun p hp ↦ hs p fun hx ↦ (cls hx).1 hp, ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
        ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs fun l hl i hi hx ↦ (cls hx).2.1 l hl i hi (inRange_self (by decide))⟩,
      ⟨rfl, rfl⟩, fun _ h _ ↦ h, fun _ h hn ↦ absurd h hn, fun _ h ↦ .inl h, fun q _ h ↦ hk q h, fun q hq ↦ hs q fun hx ↦ (cls hx).2.2 hq,
      fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ _ h ↦ (nomatch h), fun _ _ _ h ↦ (nomatch h)⟩
  have d := q1.dispatchRt P.rt.2.2.1
  refine ⟨P.rt.trans d (fun p hp ↦ P.kept p fun hx ↦ hp (.inl hx)) ⟨hc.rt.2.1, hc.rt.2.2.1, hc.rt.2.2.2.2.1⟩ hc.ready fun _ h ↦ (nomatch h),
    fun q hq hm ↦ hk q (P.kept q hq hm), fun q hq ↦ (hs q fun hx ↦ hq ?_).trans (P.same q hq)⟩
  rcases hW q hx with h | h | ⟨b, hb, hn, -, h⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (rt_disp (P.new hb hn h)))

/-! ## A point with no dispatch before it -/

/-- **From the heap's record**, for code that gives back no block of its caller. -/
theorem Before.of_heap {St : BitVec 64 → Prop} {new : List (BitVec 64 × Nat)} (hc : c.Ok) (hx : ∀ q, X q → InRegions c.rw q)
    (h : Heap c.rt c.σ c.m St [] new [] σ1 s) (hSt : ∀ q, St q → scratchRet c.m c.S q ∨ X q)
    (hret : ∀ q, scratchRet c.m c.S q → ¬ scratch c.m c.S q → s.dmem.get? q = c.m.dmem.get? q) : Before c σ1 s X := by
  have nil : ∀ {q}, ¬ InRegions [] q := fun ⟨_, h, _⟩ ↦ (nomatch h)
  have hn : ∀ {q}, ¬ c.σ.own q ∧ (c.m.dmem.get? q).isSome → ¬ scratchRet c.m c.S q → ¬ InRegions (c.rw ++ c.ro) q → ¬ St q := fun _ h2 h3 hs ↦
    (hSt _ hs).elim h2 fun hs ↦ h3 (by obtain ⟨r, hr, hq⟩ := hx _ hs; exact ⟨r, List.mem_append_left _ hr, hq⟩)
  have h1 : ∀ q, HeapBase c.σ c.m [] q → c.σ.own q ∨ (c.m.dmem.get? q).isNone := fun q hq ↦ hq.imp_right fun hq ↦ hq.elim id fun hq ↦ (nil hq).elim
  refine ⟨⟨h.dispatchRt hc.ready (fun q hq ↦ ?_) (fun _ _ _ h ↦ (nomatch h)) (fun _ _ _ _ ↦ nil) (fun _ _ ↦ nil) (fun _ _ _ h ↦ (nomatch h)) fun q hq ↦ ?_, fun q hq hm ↦ ?_, fun q hq ↦ ?_⟩,
    fun q hq ↦ ?_⟩
  · rcases hq with hq | ⟨i, hi, hq⟩
    · obtain ⟨a1, a2, -, -, a5, a6⟩ := hc.used (.inl hq)
      exact ⟨a2, hn ⟨a2, a6⟩ a1 a5, nil⟩
    · have hr : InRegions (c.sc.regions c.T) q := ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
      obtain ⟨k1, -, -, k4, -⟩ := hc.ready.1.2.2.2.1 i hi
      exact ⟨(k4 q hq).1, hn ⟨(k4 q hq).1, LocalJob.mapped_at k1.2.2.2.2.2.2.2.2.1 hq⟩ (hc.stack q hr) (hc.scratches q hr), nil⟩
  · obtain ⟨i, -, hi, hq⟩ := hq
    obtain ⟨a1, a2, -, -, a5, a6⟩ := hc.used (.inr (.inl ⟨i, hi, .inr hq⟩))
    exact ⟨a2, hn ⟨a2, a6⟩ a1 a5, nil⟩
  · exact h.kept q (fun hx ↦ hx.elim (fun hx ↦ hq (.inl hx)) nil) hm
  · by_cases hr : scratchRet c.m c.S q
    · exact hret q hr fun hx ↦ hq (.inl (.inl hx))
    · refine h.same q fun hy ↦ hq ?_
      rcases hy with hy | hy
      · exact (h1 q hy).elim (fun h ↦ .inl (.inr (.inl h))) fun h ↦ .inl (.inr (.inr (.inl h)))
      · exact (hSt q hy).elim (fun h ↦ absurd h hr) .inr
  · refine h.same q fun hy ↦ hq ?_
    rcases hy with hy | hy
    · exact (h1 q hy).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact (hSt q hy).elim .inl fun h ↦ .inr (.inr (.inr h))

/-- **What the pool reads is as at the entry.** -/
theorem Before.used (P : Before c σ1 s X) (hc : c.Ok) (hX : ∀ q, X q → InRegions c.rw q) (hq : c.Used q) : s.dmem.get? q = c.m.dmem.get? q := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := hc.used hq
  refine P.quiet q ?_
  rintro (hx | hx | hx | hx)
  · exact h1 hx
  · exact h2 hx
  · exact not_none_of_some h6 hx
  · obtain ⟨r, hr, hx⟩ := hX q hx
    exact h5 ⟨r, List.mem_append_left _ hr, hx⟩

/-- A mapped byte of a region that the function did not write is as at the entry. -/
theorem Before.region (P : Before c σ1 s X) (hc : c.Ok) {r : BitVec 64 × Nat} (hr : r ∈ c.rw ++ c.ro) (hq : InRange r.1 r.2 q) (hm : (c.m.dmem.get? q).isSome) (hX : ¬ X q) :
    s.dmem.get? q = c.m.dmem.get? q := by
  obtain ⟨h1, h2, -⟩ := hc.reg hr hq
  refine P.quiet q ?_
  rintro (hx | hx | hx | hx)
  · exact h1 hx
  · exact h2 hx
  · exact not_none_of_some hm hx
  · exact hX hx

end

end

#guard_axioms Since.step
#guard_axioms Since.quiet
#guard_axioms Before.of_heap

end ProverX64V3Clmul.Whir.FnDisp
