module

public import ProverX64V3Clmul.Ntt.Transform.HaSite
public import ProverX64V3Clmul.Ntt.Transform.TpSite
public import ProverX64V3Clmul.Ntt.HandOver.Pool
public import ProverX64V3Clmul.Ntt.HandOver.Spec
public import ProverAsm.Contract.Commit.SinkSite
import ProverAsm.Contract.Commit.BlockLog
public import ProverAsm.Commit.X64.Keep.Post
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`, the pool's path: its job is a site of the closure

- `Call.hoArgs`: the job, as the closure's proof names it.
- `Call.HandWin`: what the site has beside `PoolSite`: the closure's words in the frame, the window's finished rows, and
  the job's bytes as at `transform`'s entry.
- `hand_rs`: where the bytes are that the closure only reads. `DrainEntry.hoAt`: the premises of `hoTrampOk`.

**The premise** `Call.SinkOff` is the clause `InTaskOff` of `TransformPreOnce`, for the byte `it`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.HandOver (HoArgs HoAt)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **`hand_over`'s job**, the sink's calls with `Ss` bytes of stack: its words are in the frame. -/
def Call.hoArgs (c : Call) (Ss : Nat) : HoArgs where
  rt := c.rt
  Ss := Ss
  T := c.T
  tbs := c.sc.tbs
  off := c.sc.off
  numNtts := c.a.numNtts
  firstRow := c.a.firstRow
  held := c.a.windowRows
  lr := c.a.blockLog c.T
  env := c.fr 176
  e := c.fr 88
  clp := c.fr 296
  hs := c.fr 328
  view := c.fr 216
  w := c.a.w
  pf := c.fr 128
  pl := c.fr 152
  s := c.a.sink
  j := c.j
  J := c.J
  H := c.H

/-- The finished rows of the block from row `b`. -/
def Call.blk (c : Call) : Nat → List K :=
  blockRows c.a.N c.a.start c.a.numNtts (c.a.blockLog c.T) c.a.lane

/-- **The sink's vtable and `IN_TASK`'s byte `it` against the job** at the entry. `TransformPreOnce` says it for the
dispatcher's `it`. -/
abbrev Call.SinkOff (c : Call) (it : BitVec 64) : Prop := InTaskOff it c.a c.j c.J c.H c.m0

/-- **What directive 1246 has** beside the site, in the memory `d`: the closure's words, the window's rows finished, the
job's bytes as at the entry. -/
structure Call.HandWin (c : Call) (Ss : Nat) (d : DataMem) : Prop where
  words : (c.hoArgs Ss).Words d
  rows : ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l)))
    (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes
  job : ∀ q, JobByte c.J c.H c.m0.dmem q → d.get? q = c.m0.dmem.get? q

end

end

public section

/-- A byte of the frame from `28` on, but the lock's address at `104`, is in none of the site's words. -/
theorem hand_inWr {B q : BitVec 64} (hnw : NoWrap B 632) (h28 : B.toNat + 28 ≤ q.toNat)
    (h104 : q.toNat < B.toNat + 104 ∨ B.toNat + 112 ≤ q.toNat) : ¬ handSite.InWr B q := by
  have hB : B.toNat + 632 ≤ 2 ^ 64 := hnw
  rintro ⟨w, hw, hq⟩
  have hw : w ∈ [((0 : Nat), (8 : Nat)), (24, 4), (104, 8)] := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · have hq : InRange (B + BitVec.ofNat 64 0) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 24) 4 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega
  · have hq : InRange (B + BitVec.ofNat 64 104) 8 q := hq
    rw [po_in (by decide) (by omega)] at hq
    omega

section
variable [Host] {Stp StpS : MachineState → Prop} {c : Call} {k kh S Ss : Nat} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {m0 m : MachineData} {o : MachineState}

/-- A byte that the closure reads is one of the frame, of the sink's vtable or of the window. -/
theorem hand_rs_cases (hp : Pre c) {q : BitVec 64} (hq : InRegions (c.hoArgs Ss).rs q) :
    c.TpFr q ∨ InRange (c.a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := by
  obtain ⟨r, hr, hq⟩ := hq
  simp only [HoArgs.rs, Call.hoArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right 2
  · exact .inr (.inl hq)
  · exact .inr (.inr hq)
  all_goals
    refine .inl (tp_slot hp.fr_nw ⟨Nat.le_of_ble_eq_true rfl, Nat.zero_lt_succ _, Nat.le_of_ble_eq_true rfl, ?_⟩ hq)
    first
    | exact .inl (Nat.le_of_ble_eq_true rfl)
    | exact .inr (Nat.le_of_ble_eq_true rfl)

/-- The `call` slot of the sink's vtable is free at `drain`'s entry, and none of its bytes is one of the job's or of its
`Fresh`. -/
theorem slot_free {X : PubSite} (E : DrainEntry X c it k S ls σ m0.dmem o m) (h : PoolSite X c it ls σ m0) (hX : X.Ok)
    (hp : Pre c) (hs : c.PubShared it) (hv : c.SinkOff it)
    (hjo : JobOff c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0) (hS : S + drainFrame + 624 ≤ c.S)
    {q : BitVec 64} (hq : InRange (c.a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q) :
    c.Free S ls σ m0.dmem m q ∧ ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hjo.slot q hq
  have hm : (c.m0.dmem.get? q).isSome := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hsl, -⟩ := hp.pre
    exact BarFix.mapped hsl.1.1 hq
  exact ⟨E.free_of h hX hp hs hS h1 h2 h3 h4 h5 hm, fun hx => hx.elim (hv.slot q hq) h6, h7⟩

/-- No byte of the window is one of the job's. -/
theorem Pre.window_job (hp : Pre c) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    ¬ JobByte c.J c.H c.m0.dmem q := by
  obtain ⟨-, -, -, -, -, -, hwJ, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, hwH, -⟩ := hp.pre
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  rintro (hj | ⟨b, hb, hx⟩)
  · refine hwJ _ hq ?_
    show c.J (c.a.w + BitVec.ofNat 64 _)
    rw [← e]
    exact hj
  · refine hwH _ hq b hb ?_
    show InRange b.1 b.2 (c.a.w + BitVec.ofNat 64 _)
    rw [← e]
    exact hx

/-- **The window's words** are free at `drain`'s entry, and none of their bytes is one of the job's or of its
`Fresh`. -/
theorem window_free {X : PubSite} (E : DrainEntry X c it k S ls σ m0.dmem o m) (h : PoolSite X c it ls σ m0)
    (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) (hin : c.InlShared it) (hS : S + drainFrame + 624 ≤ c.S)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    c.Free S ls σ m0.dmem m q ∧ ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q := by
  obtain ⟨ev, tb, hN, -, -, hI⟩ := hp.inputs hin
  have hr : InRegions (c.inRs ev tb) q := ⟨(c.a.w, 8 * (c.a.windowRows * c.a.numNtts)),
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := hI q hr
  refine ⟨E.free_of h hX hp hs hS h1 h2 h3 h4 (hp.input_pool hN hr).1 h7, hp.window_job hq, hfr q hq⟩

/-- **The bytes that the closure only reads** are free at `drain`'s entry, and none of them is one of the job's or of
its `Fresh`. -/
theorem hand_rs (E : DrainEntry handSite c it k S ls σ m0.dmem o m) (h : PoolSite handSite c it ls σ m0) (hp : Pre c)
    (hs : c.PubShared it) (hin : c.InlShared it) (hv : c.SinkOff it)
    (hjo : JobOff c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0) (hS : S + drainFrame + 624 ≤ c.S)
    (hstk : ∀ q, scratchRet c.m0 c.S q → ¬ c.j.Fresh q ∧ ¬ JobByte c.J c.H c.m0.dmem q)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) {q : BitVec 64}
    (hq : InRegions (c.hoArgs Ss).rs q) :
    c.Free S ls σ m0.dmem m q ∧ ¬ JobByte c.J c.H c.m0.dmem q ∧ ¬ c.j.Fresh q := by
  rcases hand_rs_cases hp hq with hq | hq | hq
  · have hst := hstk q (hp.fr_stk hq.1)
    have h88 := hq.2.1
    exact ⟨E.free_frame h hp hs hS hq.1 (by omega) (hand_inWr hp.fr_nw (by omega) hq.2.2), hst.2, hst.1⟩
  · exact slot_free E h handSite_ok hp hs hv hjo hS hq
  · exact window_free E h handSite_ok hp hs hin hS hfr hq

/-- The bytes that the closure only reads do not wrap around. -/
theorem hand_nw (hp : Pre c) : ∀ r ∈ (c.hoArgs Ss).rs, NoWrap r.1 r.2 := by
  have hB : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
  intro r hr
  simp only [HoArgs.rs, Call.hoArgs, List.mem_cons, List.not_mem_nil, or_false] at hr
  have fr : ∀ {o n : Nat}, o < 632 ∧ o + n ≤ 632 → NoWrap (c.fr o) n := fun {o n} h => by
    unfold NoWrap
    show (c.fbase + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [po_add (by omega)]
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right 2
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hsl, -⟩ := hp.pre
    have h := hsl.2
    unfold NoWrap vtableCall at h ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · obtain ⟨_, _, -, -, hwin, -⟩ := hp.args
    exact hwin.2.2.2.2.2.1
  all_goals exact fr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- The window has a row. -/
theorem Pre.rows_pos (hp : Pre c) : 0 < c.a.windowRows := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, h, -⟩ := hp.pre
  rcases h with h | ⟨h, -⟩ <;> rw [h] <;> exact Nat.two_pow_pos _

/-- The numbers of `hand_over`'s job. -/
theorem Pre.handNum (hp : Pre c) : (c.hoArgs Ss).Num := by
  have hB := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  obtain ⟨ev, tb, -, -, hwin, -, -, h63, -⟩ := hp.args
  have hnw : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := hwin.2.2.2.2.2.1
  have hdom : c.a.firstRow + c.a.windowRows ≤ 2 ^ c.a.N := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, h, -⟩ := hp.pre
    exact h
  have h2 : 2 ^ c.a.N ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) h63
  have hd : 2 ^ c.a.blockLog c.T ∣ c.a.windowRows := Nat.dvd_of_mod_eq_zero hB.2.1
  have hpos := hp.rows_pos
  have hle : c.a.numNtts * 2 ^ c.a.blockLog c.T ≤ c.a.windowRows * c.a.numNtts := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd hpos hd)
  unfold NoWrap at hnw
  refine ⟨Nat.le_trans hB.1 h63, hd, ?_, ?_, ?_⟩
  · show c.a.firstRow + c.a.windowRows < 2 ^ 64
    omega
  · show c.a.windowRows * c.a.numNtts < 2 ^ 64
    omega
  · show c.a.numNtts * 2 ^ c.a.blockLog c.T < 2 ^ 64
    omega

/-- **The finished rows of block `i`** are in memory, as the sink is handed them. -/
theorem Call.HandWin.block (hp : Pre c) {d : DataMem}
    (hrow : ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt d (off c.a.w (8 * (r * c.a.numNtts + l)))
      (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes)
    {i : Nat} (hi : i < c.a.windowRows / 2 ^ c.a.blockLog c.T) :
    (c.blk (c.a.firstRow + i * 2 ^ c.a.blockLog c.T)).length = (c.hoArgs Ss).chunk ∧
      KsAt d ((c.hoArgs Ss).rowAddr i) (c.blk (c.a.firstRow + i * 2 ^ c.a.blockLog c.T)) := by
  have hn := hp.handNum (Ss := Ss)
  have hl := hn.mul_lt_held hi
  have hl : i * 2 ^ c.a.blockLog c.T < c.a.windowRows := hl
  have hc := hn.chunk_le hi
  have hc : i * (c.a.numNtts * 2 ^ c.a.blockLog c.T) + c.a.numNtts * 2 ^ c.a.blockLog c.T ≤
      c.a.windowRows * c.a.numNtts := hc
  obtain ⟨ev, tb, -, -, hwin, -⟩ := hp.args
  have hnw : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := hwin.2.2.2.2.2.1
  unfold NoWrap at hnw
  have hd : i * 2 ^ c.a.blockLog c.T + 2 ^ c.a.blockLog c.T ≤ c.a.windowRows := by
    obtain ⟨q, hq⟩ := hn.dvd
    have hq : c.a.windowRows = 2 ^ c.a.blockLog c.T * q := hq
    rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)] at hi
    rw [hq, Nat.mul_comm (2 ^ c.a.blockLog c.T) q, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  have hpos : 0 < c.a.numNtts * 2 ^ c.a.blockLog c.T := Nat.mul_pos hp.num_pos (Nat.two_pow_pos _)
  generalize hK : 2 ^ c.a.blockLog c.T = R at *
  have e : c.blk (c.a.firstRow + i * R) = List.ofFn (n := R * c.a.numNtts) fun j =>
      codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + i * R + j.val / c.a.numNtts) (j.val % c.a.numNtts) := by
    unfold Call.blk blockRows
    rw [hK, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have ha : ((c.hoArgs Ss).rowAddr i) = c.a.w + BitVec.ofNat 64 (8 * (i * (c.a.numNtts * R))) := by
    rw [← hK]
    rfl
  refine ⟨?_, ?_⟩
  · rw [e, List.length_ofFn, Nat.mul_comm, ← hK]
    rfl
  rw [e, ha]
  refine ProverAsm.Commit.X64.Keep.ksAt_ofFn
    (f := fun r l => codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + i * R + r) l) ?_ fun r hr l hl' => ?_
  · unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mul_comm R]
    rw [Nat.mod_eq_of_lt (a := 8 * (i * (c.a.numNtts * R))) (by omega)]
    have := Nat.mod_le (c.a.w.toNat + 8 * (i * (c.a.numNtts * R))) (2 ^ 64)
    omega
  · have h := hrow (i * R + r) (by omega) l hl'
    have e2 : 8 * (i * (c.a.numNtts * R)) + 8 * (r * c.a.numNtts + l) = 8 * ((i * R + r) * c.a.numNtts + l) := by
      rw [Nat.add_mul, Nat.mul_comm c.a.numNtts R, ← Nat.mul_assoc i R]
      omega
    show BytesAt d (c.a.w + BitVec.ofNat 64 (8 * (i * (c.a.numNtts * R))) +
      BitVec.ofNat 64 (8 * (r * c.a.numNtts + l))) _
    rw [po_off, e2, Nat.add_assoc]
    exact h

/-- **A free byte of `drain`'s entry for the dispatch** `D` of the site: off what the claims write, data memory, none of
the runtime's, and as at the site's start. -/
theorem Call.Free.disp {X : PubSite} {q : BitVec 64} (f : c.Free S ls σ m0.dmem m q)
    (E : DrainEntry X c it k S ls σ m0.dmem o m) (h : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c)
    (hs : c.PubShared it) (hv : c.VtOff it X.vtl) {slot : BitVec 64 → Prop} {stk : Nat → BitVec 64} {mem : DataMem}
    {D : Disp}
    (hD : dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk mem = D)
    (En : EntryAt D) (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) :
    (¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q) ∧ D.mem.get? q = m0.dmem.get? q := by
  obtain ⟨b1, b2⟩ := free_byte (S' := S) (job := X.job c) (lines := ls) (md := m) (c0 := 0) (stk := stk)
    (mem := mem) (slot := slot) (priv := fun _ => False) (stop := Stp) h.two (hp.entryAt hX.vt h.two hs hv)
    (E.mem.since h hX hp hs) E.rdi f.pool f.off.2.1 not_false
  rw [hD] at b1 b2
  have hm : (D.m.dmem.get? q).isSome := by rw [← hD]; exact f.mapped
  have hsc : ¬ scratch D.m (D.S + drainFrame) q := by rw [← hD]; exact f.stack
  have hn := Pl.off hm hsc
  have hrt : ¬ RtMem D.σ D.T D.lines D.m.dmem q := by
    rw [← hD]
    rintro (hx | hx | ⟨w, hw', hx⟩)
    · exact f.off.1 hx
    · exact ProverAsm.Runtime.not_none_of_some f.mapped hx
    · exact f.off.2.2 w hw' (.inr hx)
  refine ⟨⟨?_, Pl.mapped hm, fun hx => hrt (Pl.rtMem (src_iff.1 hx)), b1⟩, (Pl.eq hn).trans ?_⟩
  · intro hl
    exact (show D.Stacks q ∨ D.Id q ∨ D.Ctr q from hl).elim (fun hx =>
      (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from hx).elim hn hsc) fun hx =>
        hx.elim b2 (En.not_ctr b1)
  · rw [← hD]
    exact f.same

/-- **The job's heap for the dispatch** `D` of a site is the entry's, when the job's bytes are as at the entry at the
site's start. -/
theorem DrainEntry.heap_disp {X : PubSite} {Loc : Type} {P : SinkParts Loc}
    (E : DrainEntry X c it k S ls σ m0.dmem o m) (h : PoolSite X c it ls σ m0) (hX : X.Ok) (hp : Pre c)
    (hS : S + drainFrame + 624 ≤ c.S) (hC : P.j.Composes P.J P.H)
    (SO : SinkStart P c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0)
    (hj : ∀ q, JobByte P.J P.H c.m0.dmem q → m0.dmem.get? q = c.m0.dmem.get? q) {slot : BitVec 64 → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp}
    (hD : dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk mem = D)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : P.H D.mem = P.H c.m0.dmem := by
  refine (SO.reads c.m0.dmem D.mem fun q hq => ?_).symm
  have hq : JobByte P.J P.H c.m0.dmem q := hq
  obtain ⟨-, j2, -⟩ := SO.job q hq
  have hns : ¬ scratchRet c.m0 c.S q := fun hx => (SO.stk q hx).2 hq
  have hP : ¬ InRange c.pool poolBytes q := fun hx => j2 (.inl ⟨h.two, .inl hx⟩)
  have a1 : m.dmem.get? q = m0.dmem.get? q := E.mem.far hX hp hns hP
  have a2 : m0.dmem.get? q = c.m0.dmem.get? q := hj q hq
  have hm : (m.dmem.get? q).isSome := by
    rw [a1, a2]
    rcases hq with hj | ⟨b, hb, hx⟩
    · exact hC.mapped _ _ SO.inv hj
    · exact live_mapped ⟨hp.pre.2.2.1.2.1, hp.pre.2.2.1.2.2.1, hp.pre.2.2.1.2.2.2.2.1⟩ (SO.live b hb) hx
  have hn : ¬ ∃ w < D.T, D.Stk w q := Pl.off (by rw [← hD]; exact hm) (by
    rw [← hD]
    exact fun hx => hns (hp.callee_stk hS E.rsp (BarFix.toRet hx)).1)
  rw [Pl.eq hn, ← hD]
  exact (a1.trans a2).symm

/-- **The claims' stacks are off `Bad`**, inside the hole, for a call whose stack is off it. -/
theorem DrainEntry.stacks_off {X : PubSite} (E : DrainEntry X c it k S ls σ m0.dmem o m) (hp : Pre c)
    (hS : S + drainFrame + 624 ≤ c.S) {Bad : BitVec 64 → Prop} (hbad : ∀ q, Bad q → InHole q)
    (hstk : ∀ q, scratchRet c.m0 c.S q → ¬ Bad q) {slot : BitVec 64 → Prop} {stk : Nat → BitVec 64} {mem : DataMem}
    {D : Disp}
    (hD : dispOf c.rt S c.T c.sc.tbs c.sc.off (X.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk mem = D)
    (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) {q : BitVec 64} (hq : D.Stacks q) : ¬ Bad q :=
  fun hx => by
    have sc : scratch D.m (D.S + drainFrame) q → False := fun hx' => by
      rw [← hD] at hx'
      exact hstk q (hp.callee_stk hS E.rsp (BarFix.toRet hx')).1 hx
    exact (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from hq).elim
      (fun hx' => (Pl.stk hx').2.elim sc fun hx' => hx'.2.2 (hbad q hx)) sc

/-- **The premises of `hoTrampOk`** at the site, for one place of the claims' stacks: `P` has the sink's part, `Bad` is
inside the hole. -/
theorem DrainEntry.hoAt {Loc : Type} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
    (E : DrainEntry handSite c it k S ls σ m0.dmem o m) (h : PoolSite handSite c it ls σ m0) (hp : Pre c)
    (hs : c.PubShared it) (hv : c.VtOff it handOverVtableLabel) (hin : c.InlShared it) (hsv : c.SinkOff it)
    (hjo : JobOff c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hS : S + drainFrame + 624 ≤ c.S) (hw : c.HandWin Ss m0.dmem)
    (hkh : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code kh)
    (hfr : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → ¬ c.j.Fresh q) (hSs : Ss + 32 ≤ S)
    (hC : P.j.Composes P.J P.H)
    (hbad : ∀ q, Bad q → InHole q) (hstk : ∀ q, scratchRet c.m0 c.S q → ¬ Bad q)
    (SO : SinkStart P c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0)
    (e1 : P.S = Ss) (e2 : P.sink = c.a.sink) (e3 : P.j = c.j) (e4 : P.J = c.J) (e5 : P.H = c.H)
    (e6 : P.first = c.a.firstRow) (e7 : P.k = c.a.blockLog c.T) (e8 : P.blk = c.blk) {slot : BitVec 64 → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem}
    (En : EntryAt (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk
      mem))
    (hB : BarFix (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk
      mem))
    (Pl : ProverAsm.Runtime.Placed S c.T stk σ m mem) :
    HoAt (dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk mem)
      (c.hoArgs Ss) kh P Bad := by
  generalize hD : dispOf c.rt S c.T c.sc.tbs c.sc.off (handSite.job c) c.cell σ ls 0 m slot (fun _ => False) Stp stk
    mem = D at En hB ⊢
  have Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem := by rw [← hD]; exact Pl
  have hstkJ : ∀ q, scratchRet c.m0 c.S q → ¬ c.j.Fresh q ∧ ¬ JobByte c.J c.H c.m0.dmem q := by
    rw [← e3, ← e4, ← e5]
    exact SO.stk
  -- a byte that the closure reads
  have rs : ∀ q, InRegions (c.hoArgs Ss).rs q → (¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧
      ¬ D.Barred q ∧ GotApart q 1) ∧ D.mem.get? q = m0.dmem.get? q ∧ ¬ JobByte c.J c.H c.m0.dmem q ∧
        ¬ c.j.Fresh q := fun q hq => by
    obtain ⟨f, hj, hf⟩ := hand_rs E h hp hs hin hsv hjo hS hstkJ hfr hq
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := f.disp E h handSite_ok hp hs hv hD En Pl
    exact ⟨⟨a1, a2, a3, a4, f.off.2.1⟩, a5, hj, hf⟩
  -- the job's heap is the entry's
  have hheap : P.H D.mem = P.H c.m0.dmem :=
    E.heap_disp h handSite_ok hp hS hC SO (fun q hq => hw.job q (by rw [← e4, ← e5]; exact hq)) hD Pl
  have hrow : ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt D.mem (off c.a.w (8 * (r * c.a.numNtts + l)))
      (codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes := fun r hr l hl j hj => by
    have hj8 : j < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    refine ((rs _ ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, by simp [HoArgs.rs, Call.hoArgs], ?_⟩).2.1).trans
      (hw.rows r hr l hl j hj)
    show InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
      (c.a.w + BitVec.ofNat 64 (8 * (r * c.a.numNtts + l)) + BitVec.ofNat 64 j)
    rw [po_off]
    exact ProverAsm.Runtime.inRange_ofLt hlt
  have ht : D.job.tasks = c.a.windowRows / 2 ^ c.a.blockLog c.T := by rw [← hD]; rfl
  exact {
    entryOk := En.ok Pl
    bar := hB
    chunk := Nat.ne_of_gt (Nat.mul_pos hp.num_pos (Nat.two_pow_pos _))
    code := hkh
    entry := by
      rw [← hD]
      exact ProverX64V3Clmul.Ntt.HandOver.vtEntry_eq.trans (hkh.label ProverX64V3Clmul.Ntt.HandOver.code_0)
    data := by rw [← hD]; rfl
    tasks := ht
    sink := e2
    stack := by rw [e1, ← hD]; exact hSs
    num := hp.handNum
    nw := hand_nw hp
    words := hw.words.of_agree fun q hq => (rs q hq).2.1
    rs := fun q hq => by
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, -, a6, a7⟩ := rs q hq
      exact ⟨a1, a2, a3, a4, a5, fun hx => a6 (.inl (by rw [← e4]; exact hx)), by rw [e3]; exact a7⟩
    first := e6
    lr := e7
    rows := fun i hi => by
      rw [e6, e7, e8]
      exact Call.HandWin.block hp hrow (by rw [← ht]; exact hi)
    room := fun w hw' => ⟨(Pl.room w hw').1, (Pl.room w hw').2.1⟩
    bad := fun q hq => E.stacks_off hp hS hbad hstk hD Pl hq
    got := fun q hq => (SO.job q (.inl hq)).1.2.1
    heap := fun b hb q hx hq => (rs q hq).2.2.1 (by
      rw [← e4, ← e5]
      exact .inr ⟨b, by rw [← hheap]; exact hb, hx⟩) }

end

end

#guard_axioms Call.Free.disp
#guard_axioms DrainEntry.heap_disp
#guard_axioms DrainEntry.stacks_off
#guard_axioms DrainEntry.hoAt

end ProverX64V3Clmul.Ntt.Transform
