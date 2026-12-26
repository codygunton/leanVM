module

public import ProverX64V3Clmul.Trace.Append.Link
public import ProverX64V3Clmul.Trace.Append.Inline
public import ProverAsm.Runtime.PoolCarry

/-!
# `RowSet::append`: from a table's join to the next table's dispatch (x86-64)

- `link_step`: from a table's join's end (`BJoin`), after `between_spec`'s step, the next table's
  dispatch's hypotheses hold with the canonical ghosts (`DEntry`, `AGhost.dg`) and the link carries
  on (`Link`).
- `run_step`: what a step (`between_spec`, `epilogue_spec`) keeps of the run's frame.
- `tail_hyps`: at the `KECCAK` table's join's end, the epilogue's hypotheses.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

/-! ## The frame as numbers -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {F sf : BitVec 64} {Q : Parts}
  {start : Nat} {K Z : BitVec 64 → Prop} {B : List (BitVec 64 × Nat)} {m : MachineData}

/-- The frame through the return address, as numbers. -/
theorem ProHyp.nums (h : ProHyp rt S σ F sf Q start K Z B m) :
    (F - 8#64).toNat = F.toNat - 8 ∧ F.toNat + 224 ≤ 2 ^ 64 ∧ S + 8 ≤ F.toNat ∧
      (rspOf m).toNat = F.toNat + 216 := by
  have hfn := h.frameNw
  have hlo := h.frameLo
  have eF : (F - 8#64).toNat = F.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  refine ⟨eF, by omega, hlo, ?_⟩
  show (reg m .rsp).toNat = _
  rw [h.rsp, slot, toNat_add_ofNat _ _ (by omega)]

/-- The entry's stack, from `S + 8` bytes below the frame through the return address, is data
memory. -/
theorem ProHyp.mapped (h : ProHyp rt S σ F sf Q start K Z B m) {q : BitVec 64}
    (h1 : F.toNat - (S + 8) ≤ q.toNat) (h2 : q.toNat < F.toNat + 224) : (m.dmem.get? q).isSome := by
  obtain ⟨-, hF, hlo, hrsp⟩ := h.nums
  obtain ⟨⟨-, -, hmap⟩, -⟩ := h.pre
  have hq : scratchRet m (S + 224) q := by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
    omega
  unfold scratchRet InRange at hq
  have := hmap _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

end

theorem upper_nums {F q : BitVec 64} (hF : F.toNat + 224 ≤ 2 ^ 64) (hq : upper F q) :
    F.toNat + 168 ≤ q.toNat ∧ q.toNat < F.toNat + 224 := by
  have e : (slot F 168).toNat = F.toNat + 168 := by rw [slot, toNat_add_ofNat _ _ (by omega)]
  have := toNat_of_inRange (by rw [e]; omega) hq
  omega

theorem upper_slot {F : BitVec 64} {o i : Nat} (h1 : 168 ≤ o) (h2 : o + i < 224) :
    upper F (slot F o + BitVec.ofNat 64 i) := by
  rw [slot_add_slot, show o + i = 168 + (o + i - 168) by omega, ← slot_add_slot]
  exact inRange_off0 (by omega) (by decide)

theorem low_nums {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hq : low F S q) :
    F.toNat - (S + 8) ≤ q.toNat ∧ q.toNat < F.toNat + 168 := by
  have e := hF.lowBase
  have := hF.hi
  have := hF.lo
  have := toNat_of_inRange (by rw [e]; omega) hq
  omega

/-! ## What the precondition gives -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A byte one table keeps is kept by every earlier table's dispatch. -/
theorem AGhost.kd_of {A : AGhost} {tb t : Tbl} (h : tb.idx ≤ t.idx) {q : BitVec 64} (hq : (A.g t).K q) :
    A.Kd tb q :=
  ⟨t, h, hq⟩

namespace AppendPre

variable (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- What the resize keeps, the dispatch keeps. -/
theorem kd_of_krd {tb : Tbl} {q : BitVec 64} (hq : A.Krd tb q) : A.Kd tb q :=
  (hpre.thyp tb).zKeep q ((hpre.rtab tb).zKr q hq)

/-- A kept byte is off the frame through the return address and not the runtime's at the entry. -/
theorem k_off {tb : Tbl} {q : BitVec 64} (hq : A.Kd tb q) :
    ¬ InRange (A.F - 8#64) 232 q ∧ ¬ A.σ0.own q := by
  obtain ⟨t, -, ht⟩ := hq
  exact hpre.pro.keep q ⟨t, Nat.zero_le _, ht⟩

/-- `IN_TASK` is a byte every dispatch keeps. -/
theorem it_kd (tb : Tbl) : A.Kd tb A.it :=
  hpre.kd_of_krd ((hpre.pub tb).pubK A.it (.inr (.inl (by simp [InRange]))))

/-- `IN_TASK` is off the frame through the return address. -/
theorem it_off {q : BitVec 64} (hq : InRange A.it 1 q) : ¬ InRange (A.F - 8#64) 232 q :=
  (hpre.k_off (tb := .xor) (by rw [eq_of_inRange_one hq]; exact hpre.it_kd .xor)).1

/-- The saved registers' words are off `IN_TASK`. -/
theorem upper_not_it {q : BitVec 64} (hq : upper A.F q) : ¬ InRange A.it 1 q := fun hit ↦ by
  obtain ⟨eF, hF, -, -⟩ := hpre.pro.nums
  have := upper_nums hF hq
  exact hpre.it_off hit ((Runtime.inRange_iff (by omega)).mpr (by omega))

/-- `IN_TASK` is clear at the entry. -/
theorem it0 : m0.dmem.get? A.it = some 0 := by
  have hi := (hpre.pub .xor).pub.inTask
  have h1 := hi.1 0 (by decide)
  have h2 := wordOf_zero_byte hi.2 (i := 0) (by decide)
  rw [add_ofNat_zero] at h1 h2
  revert h1 h2
  generalize m0.dmem.get? A.it = o
  cases o <;> simp_all

end AppendPre

end

/-! ## The `KECCAK` join's end to the epilogue -/

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- **At the `KECCAK` join's end, the epilogue's hypotheses**: from `BJoin`'s facts, the entry's
saved words in the frame at bytes the step keeps, the frame through the return address not
wrapping, RSP at the entry the return address's slot. -/
theorem tail_hyps (hpre : AppendPre rt S Sw Sd A m0) {n : Nat} {σ : RtState} {X : BCtx} (hXF : X.F = A.F)
    {m : MachineData} (hb : BHyp rt S σ X m) (hl : Link rt S n A m0 σ m.dmem)
    (hW : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → ¬ upper A.F q) :
    PSaved X.F m0 m.dmem ∧ (∀ q, upper X.F q → BKeep σ X S m q ∧ ¬ X.W q) ∧
      X.F.toNat + 224 ≤ 2 ^ 64 ∧ rspOf m0 = slot X.F 216 := by
  obtain ⟨-, hF, hlo, -⟩ := hpre.pro.nums
  refine ⟨hXF ▸ hl.saved, fun q hq ↦ ?_, hXF ▸ hF, hXF ▸ hpre.pro.rsp⟩
  rw [hXF] at hq
  have hn := upper_nums hF hq
  have hrsp : (rspOf m).toNat = A.F.toNat := by rw [show rspOf m = reg m .rsp from rfl, hb.rsp, hXF]
  refine ⟨⟨(hl.frame q (.inr hq)).1, fun hf ↦ hW q (.inr hf) hq, fun hs ↦ ?_,
    hl.kept q (hpre.pro.mapped (by omega) hn.2)⟩, fun hw ↦ hW q (.inl ⟨hw, hpre.upper_not_it hq⟩) hq⟩
  rw [KeccakGkr.scratch_iff (by omega)] at hs
  omega
end

/-! ## The step's blocks and memory -/

theorem Tbl.bt_nxt : ∀ tb : Tbl, tb ≠ .kec → tb.bt.nxt = tb.next.tOff
  | .xor, _ | .mul, _ | .set, _ | .deref, _ | .jump, _ => rfl
  | .kec, h => absurd rfl h

namespace BCtx

variable (X : BCtx)

theorem mem_of_liveAfter {l : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (h : b ∈ X.liveAfter l) :
    b ∈ l := by
  unfold liveAfter at h
  have h1 : b ∈ X.live1 l := by
    by_cases ht : X.tcap = 0
    · rwa [ite_eq_left_of_eq_true _ _ (eq_true ht)] at h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)] at h; exact List.mem_of_mem_erase h
  unfold live1 at h1
  by_cases hd : X.dcap = 0
  · rwa [ite_eq_left_of_eq_true _ _ (eq_true hd)] at h1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)] at h1; exact List.mem_of_mem_erase h1

/-- A live block's byte that the step does not free: the block stays live. -/
theorem mem_liveAfter {l : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (h : b ∈ l)
    (hf : 0 < b.2 → ¬ X.Freed b.1) : b ∈ X.liveAfter l := by
  have hb : ∀ {n : Nat} {a : BitVec 64}, 0 < n → b = (a, n) → X.Freed a → False := fun hn e hfr ↦ by
    subst e; exact hf hn hfr
  have hin : ∀ {a : BitVec 64} {n : Nat}, 0 < n → InRange a n a := fun hn ↦ by simpa [InRange] using hn
  unfold liveAfter live1
  have h1 : b ∈ (if X.dcap = 0 then l else l.erase (X.dptr, 8 * X.dcap)) := by
    by_cases hd : X.dcap = 0
    · rwa [ite_eq_left_of_eq_true _ _ (eq_true hd)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
      exact (List.mem_erase_of_ne fun e ↦ hb (by omega) e (.inl ⟨hd, hin (by omega)⟩)).mpr h
  by_cases ht : X.tcap = 0
  · rwa [ite_eq_left_of_eq_true _ _ (eq_true ht)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    exact (List.mem_erase_of_ne fun e ↦ hb (by omega) e (.inr ⟨ht, hin (by omega)⟩)).mpr h1

end BCtx

/-- A thread's scratch survives a change of memory that keeps its bytes and data memory mapped. -/
theorem ScratchAt.of_agree {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line) (hk : Kept d d')
    (hag : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q) : ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs⟩, hal, hnw, hml, hmc, hcnw⟩ := h
  have hw : ∀ {o n v : Nat}, o + n ≤ scratchCellBytes → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun hon hw ↦ hw.of_agree fun i hi ↦ by
    rw [add_ofNat_add_ofNat]
    exact hag _ (inRange_off0 (by omega) (by unfold scratchCellBytes; omega))
  refine ⟨?_, ?_, ?_, ⟨len, ?_, hlen⟩, ⟨s, ?_, hs⟩, hal, hnw, fun i hi ↦ hk _ (hml i hi),
    fun i hi ↦ hk _ (hmc i hi), hcnw⟩
  · have := hw (o := 0) (n := 8) (by unfold scratchCellBytes; omega) (by rwa [add_ofNat_zero])
    rwa [add_ofNat_zero] at this
  · exact hw (o := 8) (n := 8) (by unfold scratchCellBytes; omega) h8
  · exact hw (o := 16) (n := 8) (by unfold scratchCellBytes; omega) h16
  · exact hw (o := 24) (n := 8) (by unfold scratchCellBytes; omega) h24
  · exact hw (o := 32) (n := 1) (by unfold scratchCellBytes; omega) h32

/-- A source row survives a change of memory that keeps the sources' bytes. -/
theorem SrcRow.of_agree {tb : Tbl} {Q : Parts} {start : Nat} {src : Nat → Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {d d' : DataMem} {p c j : Nat} (hp : p < Q.P) (hc : c < Q.nc p)
    (hj : j < Q.cl p c) (hfit : tb.kind.size * Q.cl p c < 2 ^ 64) (hofit : 4 * Q.ol p < 2 ^ 64)
    (h : SrcRow tb.kind Q start src bytes d p c j)
    (hag : ∀ q, SrcBytes tb.kind Q src q → d'.get? q = d.get? q) :
    SrcRow tb.kind Q start src bytes d' p c j := by
  obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := h
  have hrow : ∀ {o : Nat}, o < tb.kind.size →
      SrcBytes tb.kind Q src (src p c + BitVec.ofNat 64 (tb.kind.size * j) + BitVec.ofNat 64 o) :=
    fun ho ↦ ⟨p, hp, c, hc, .inr (.inl (by
      rw [add_ofNat_add_ofNat]; exact inRange_off0 (row_off_lt hj ho) hfit))⟩
  have hpk := tb.kind_pc
  have hbk := tb.kind_br
  refine ⟨pc, br, off, hpc.of_agree fun i hi ↦ ?_, hbr.of_agree fun i hi ↦ ?_, hlt,
    hoff.of_agree fun i hi ↦ ?_, fun b hb' ↦ ?_⟩
  · rw [add_ofNat_add_ofNat (src p c + _)]; exact hag _ (hrow (by omega))
  · rw [add_ofNat_add_ofNat (src p c + _)]; exact hag _ (hrow (by omega))
  · rw [add_ofNat_add_ofNat]
    exact hag _ ⟨p, hp, c, hc, .inr (.inr (inRange_off0 (by omega) hofit))⟩
  · rw [hb b hb', hag _ (hrow hb')]

/-! ## The ghosts' blocks -/

theorem AGhost.mem_Bd {A : AGhost} {tb t : Tbl} (h : tb.idx ≤ t.idx) {b : BitVec 64 × Nat}
    (hb : b ∈ (A.g t).B) : b ∈ A.Bd tb := by
  unfold AGhost.Bd
  exact List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨by cases t <;> simp [Tbl.all], by simpa using h⟩, hb⟩

theorem AGhost.of_mem_Bd {A : AGhost} {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ A.Bd tb) :
    ∃ t, tb.idx ≤ t.idx ∧ b ∈ (A.g t).B := by
  unfold AGhost.Bd at hb
  obtain ⟨t, ht, hbt⟩ := List.mem_flatMap.mp hb
  exact ⟨t, by simpa using (List.mem_filter.mp ht).2, hbt⟩

/-! ## What the pool's threads may write, at the entry of a call that dispatches -/

/-- The workers' scratches as a call's precondition names them (`Scratches` is this file's own). -/
abbrev CallScratches := ProverAsm.Statement.Commit.X64.Scratches

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {p wp cell vt : BitVec 64} {sc : CallScratches}
  {rs : List (BitVec 64 × Nat)} {m : MachineData} {q : BitVec 64}

/-- **The pool's memory and what a worker that starts late writes** (`EntryOk`): mapped, off the call's stack,
the runtime's memory and its GOT slots, the workers' scratches and the regions `rs`. -/
theorem entry_late (h2 : 2 ≤ T) (E : EntryOk rt S σ T p wp cell sc rs vt m)
    (hq : PoolMem p wp T m.dmem q ∨ LateMem σ T sc.tbs q) :
    (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧
      (∀ i < T, ¬ InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) ∧ ¬ InRegions rs q := by
  have hb : PoolBytes σ T p wp cell sc.tbs m.dmem q ∧ (m.dmem.get? q).isSome := by
    rcases hq with hq | hq | ⟨w, -, hw, hq⟩
    · exact ⟨.inl (.inl hq), (E.ready.1.2.1 h2).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq⟩
    · exact ⟨.inr (.inr ⟨h2, hq⟩), (E.shared.2.2.2.2.2 h2).1 q (.inl hq)⟩
    · exact ⟨.inr (.inl ⟨w, hw, .inr hq⟩), ((E.ready.1.2.2.2.1 w hw).2.2.2.2.2.1 q (.inl hq)).1⟩
  obtain ⟨a, b, c, e⟩ := E.shared.2.2.2.1 q hb.1
  refine ⟨hb.2, a, b, c, fun i hi h ↦ e ?_, fun ⟨r, hr, h⟩ ↦ e ⟨r, List.mem_append_right _ hr, h⟩⟩
  rcases h with h | h
  · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩), h⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_flatMap.2
      ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩), h⟩

/-- Such a byte is none of the statics that a dispatch reads. -/
theorem entry_pub (h2 : 2 ≤ T) (E : EntryOk rt S σ T p wp cell sc rs vt m)
    (hq : PoolMem p wp T m.dmem q ∨ LateMem σ T sc.tbs q) :
    ¬ DispatchStatics cell q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q :=
  hq.elim ((E.ready.1.2.1 h2).statics q) fun h ↦ (E.ready.2.2.1 h2 q h).2.2

end

/-! ## The pool's blocks

The pool's memory (`PoolR`) lies in the pool's own heap blocks, live at the entry, which the run keeps live and
no table keeps (`AppendPre.poolLive`). `AppendPre.pool_live` carries this to every link: the run frees
or moves only the tables' old buffers and the workers' old lines, none of them a pool block
(`Link.liveKeep`). So no block a table keeps holds a pool byte (`notB_of_pool`). -/

/-- **A byte in a live block no table keeps live is in none of table `tb`'s dispatch's blocks**
(`AGhost.Bd`) that is live. -/
theorem notB_of_pool {A : AGhost} {σ : RtState} {d : DataMem} (hla : LiveApart σ d)
    {b0 : BitVec 64 × Nat} (hb0 : b0 ∈ σ.live) {q : BitVec 64} (hin0 : InRange b0.1 b0.2 q)
    (hn : ∀ t, b0 ∉ (A.g t).B) {tb : Tbl} {b : BitVec 64 × Nat} (hb : b ∈ A.Bd tb) (hbl : b ∈ σ.live) :
    ¬ InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨t, -, hbt⟩ := A.of_mem_Bd hb
  exact inRange_live_apart hla hb0 hbl (fun e ↦ hn t (e ▸ hbt)) hin0 hin

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

namespace AppendPre

variable (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- **The pool's memory after `n` tables**: each of its bytes at the entry in a block live at `σ`
that no table keeps live. -/
theorem pool_live (hT : 2 ≤ A.T) {rt' : Runtime} {n : Nat} {σ : RtState} {d : DataMem}
    (hl : Link rt' S n A m0 σ d) {q : BitVec 64} (hq : A.PoolR m0.dmem q) :
    ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ ∀ tb, b ∉ (A.g tb).B := by
  obtain ⟨b, hb, hin, hk, hn⟩ := hpre.poolLive hT q hq
  exact ⟨b, hl.liveKeep b hb hk, hin, hn⟩

/-- The pool's memory: bytes table `tb`'s dispatch keeps. -/
theorem pool_kd (hT : 2 ≤ A.T) (tb : Tbl) {q : BitVec 64} (hq : A.PoolR m0.dmem q) :
    A.Kd tb q :=
  hpre.poolK hT tb q hq

/-- **The pool's memory at the entry**, for table `tb`'s dispatch: kept by it, live at the entry's
runtime and in none of its blocks. -/
theorem kp0 (tb : Tbl) {q : BitVec 64} (hq : A.PoolQ m0.dmem q) :
    A.Kd tb q ∧ InLive A.σ0 q ∧ ∀ b ∈ A.Bd tb, ¬ InRange b.1 b.2 q := by
  obtain ⟨h2, hq⟩ := hq
  obtain ⟨b, hb, hin, -, hn⟩ := hpre.poolLive h2 q (.inl hq)
  refine ⟨hpre.pool_kd h2 tb (.inl hq), ⟨b, hb, hin⟩, fun b' hb' ↦ ?_⟩
  obtain ⟨t, -, hbt⟩ := A.of_mem_Bd hb'
  exact notB_of_pool hpre.pro.pre.2.2.1 hb hin hn hb' (hpre.pro.bLive b' (A.mem_Bd (Nat.zero_le _) hbt))

/-! ### What the pool's threads may write is apart from all else -/

theorem it_tbs (h2 : 2 ≤ A.T) : A.it = A.tbs 0 + addrOf inTaskDtpoffLabel := by
  rw [hpre.tb0 h2]; rfl

/-- The pool at the entry. -/
theorem pool (h2 : 2 ≤ A.T) : PoolPre A.p A.wp A.T A.it A.cell A.σ0 m0.dmem := by
  rw [hpre.it_tbs h2]
  exact (hpre.entry h2 .xor).ready.1.2.1 h2

/-- The workers' scratches at the entry. -/
theorem scr0 (h2 : 2 ≤ A.T) : TlsScratch A.σ0 A.T A.tbs A.off A.lines0 m0.dmem :=
  (hpre.entry h2 .xor).ready.1.2.2.2.1

/-- The frame, the stack below it and the saved registers' words are the call's stack. -/
theorem ret_of_frame {q : BitVec 64} (hq : low A.F S q ∨ upper A.F q) : scratchRet m0 (S + 224) q := by
  obtain ⟨-, hF224, hlo, hrsp0⟩ := hpre.pro.nums
  rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]
  rcases hq with hq | hq
  · have := low_nums (hpre.thyp .xor).frame hq; omega
  · have := upper_nums hF224 hq; omega

/-- **What the pool's threads may write**: mapped at the entry, off the call's stack, the runtime's
memory, its GOT slots, the workers' scratches and all that the call writes or gives back. -/
theorem x_ok (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : A.PoolX m0.dmem q) :
    (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 (S + 224) q ∧ ¬ A.σ0.own q ∧ GotApart q 1 ∧
      (∀ i < A.T, ¬ InScratch (scratchCell (A.tbs i) A.off) (A.lines0 i) q) ∧ ¬ InRegions A.rs q := by
  obtain ⟨a, b, c, d, e, f⟩ := entry_late (sc := ⟨A.tbs, A.off, A.lines0⟩) h2 (hpre.entry h2 .xor) hq
  exact ⟨a, b, c, d, e, f⟩

/-- The runtime never owns or hands out such a byte. -/
theorem x_fresh (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : A.PoolX m0.dmem q) (n : Nat) : ¬ A.FreshN n m0 q := by
  obtain ⟨a, -, b, -, c, e⟩ := hpre.x_ok h2 hq
  rintro ((h | h | ⟨-, i, hi, h⟩) | ⟨t, -, h⟩)
  · exact b h
  · exact KeccakGkr.not_isNone_of_isSome a h
  · exact c i hi (.inr h)
  · exact e (hpre.rsWr t q (.inr (.inl h)))

/-- No table's run writes such a byte. -/
theorem x_wr (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : A.PoolX m0.dmem q) (tb : Tbl) : ¬ (A.g tb).Wr tb A.sf q :=
  fun h ↦ (hpre.x_ok h2 hq).2.2.2.2.2 (hpre.rsWr tb q h)

/-- Such a byte is off the frame, the stack below it and the saved registers' words. -/
theorem x_frame (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : A.PoolX m0.dmem q) : ¬ (low A.F S q ∨ upper A.F q) :=
  fun h ↦ (hpre.x_ok h2 hq).2.1 (hpre.ret_of_frame h)

/-- Such a byte is not `IN_TASK`. -/
theorem x_it (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : A.PoolX m0.dmem q) : ¬ InRange A.it 1 q := fun hit ↦ by
  rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hit] at hq
  rcases hq with hq | hq
  · exact (hpre.pool h2).itApart hq
  · rw [hpre.it_tbs h2] at hq
    exact ((hpre.entry h2 .xor).ready.2.2.2 h2).1 hq

/-- Such a byte is none of the statics that a dispatch reads. -/
theorem x_pub (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : A.PoolX m0.dmem q) : ¬ (Statics q ∨ InRange A.cell 8 q) := by
  have ⟨a, b⟩ := entry_pub h2 (hpre.entry h2 .xor) hq
  rintro ((h | h | h) | h)
  · exact a (.inl h)
  · exact a (.inr (.inl h))
  · exact b h
  · exact a (.inr (.inr h))

/-- The run changes none of the statics that a dispatch reads. -/
theorem pub_not_may (h2 : 2 ≤ A.T) {q : BitVec 64} (hq : Statics q ∨ InRange A.cell 8 q) : ¬ AppMay S A m0 q := by
  have hb : PoolBytes A.σ0 A.T A.p A.wp A.cell A.tbs m0.dmem q := by
    rcases hq with (h | h | h) | h
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inl (.inr (.inr (.inr (.inl h))))
  obtain ⟨a, b, -, e⟩ := (hpre.entry h2 .xor).shared.2.2.2.1 q hb
  have hF := hpre.fpPub .xor q hq
  rintro (h | h | h | (⟨t, h⟩ | ⟨-, h⟩ | ⟨-, i, hi, h⟩) | h)
  · exact b h
  · exact KeccakGkr.not_isNone_of_isSome
      ((hpre.thyp .xor).keepMapped q ⟨.xor, Nat.le_refl _, hpre.fpK .xor q hF⟩) h
  · exact a (BarFix.toRet h)
  · obtain ⟨r, hr, h⟩ := hpre.rsWr t q h
    exact e ⟨r, List.mem_append_right _ hr, h⟩
  · exact hpre.x_pub h2 h hq
  · rcases h with h | h
    · exact e ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩), h⟩
    · exact e ⟨_, List.mem_append_left _ (List.mem_flatMap.2
        ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩), h⟩
  · exact hpre.fpIt .xor q hF h

end AppendPre

/-! ### The workers that have started since the entry -/

omit [Kraken.Labels] in
/-- Worker 0's entry is in the array. -/
theorem arr_zero {T : Nat} {wp q : BitVec 64} (h2 : 2 ≤ T) (h : InRange wp workerBytes q) :
    InRange wp (workerBytes * T) q := by
  have : workerBytes * 1 ≤ workerBytes * T := Nat.mul_le_mul_left _ (by omega)
  unfold InRange at *
  omega

omit [Kraken.Labels] in
/-- The pool's memory later, in the entry's terms. -/
theorem poolR_of_woken {d : DataMem} (hw : ProverAsm.Runtime.Woken A.T A.wp A.σ0.thr m0.dmem d)
    (h0 : ∀ q, InRange A.wp workerBytes q → d.get? q = m0.dmem.get? q) {q : BitVec 64}
    (hq : PoolMem A.p A.wp A.T d q) : A.PoolR m0.dmem q := by
  obtain ⟨h2, hq | hq | ⟨i, hi, ho, hq⟩⟩ := hq
  · exact .inl ⟨h2, .inl hq⟩
  · exact .inl ⟨h2, .inr (.inl hq)⟩
  · have hq : InRange (threadOf d A.wp i + BitVec.ofNat 64 threadParker) 4 q := hq
    rcases hw.started h0 hi ho with ⟨h1, e⟩ | ⟨h1, e⟩
    · rw [e] at hq
      exact .inl ⟨h2, .inr (.inr ⟨i, hi, h1, hq⟩)⟩
    · rw [e] at hq
      exact .inr ⟨i, h1, hi, BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide)
        (show threadBytes ≤ 2 ^ 32 by decide)⟩

namespace AppendPre

variable (hpre : AppendPre rt S Sw Sd A m0)
include hpre

theorem loose {n : Nat} {q : BitVec 64} (h : A.FreshN n m0 q) : Loose A.σ0 A.T A.lines0 A.rs m0.dmem q := by
  rcases h with (h | h | ⟨-, h⟩) | ⟨t, -, h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr (hpre.rsWr t q (.inr (.inl h)))

/-- **From the entry to a link**, with two threads at least and the workers' lines at `lines`: what the
runtime could change at the link, it could change at the entry, or the call gave it. -/
theorem since (h2 : 2 ≤ A.T) {rt' : Runtime} {n : Nat} {σ : RtState} {d : DataMem} (hl : Link rt' S n A m0 σ d)
    {lines : Nat → BitVec 64 × Nat}
    (hln : ∀ i < A.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → A.FreshN n m0 q) :
    CallSince A.T A.p A.wp A.rs A.σ0 A.lines0 m0.dmem σ lines d where
  kept q _ hm := hl.kept q hm
  own q h := hpre.loose (hl.ownSub q h)
  lines i hi q h := hpre.loose (hln i hi q h)
  threads := hl.thr
  workers := (hl.pool h2).2.2.2.2.2.2.2.1.2.trans (hpre.pool h2).pool.2.2.2.2.2.2.2.1.2.symm
  started _ hi ho := (hl.woken h2).started (hl.arr0 h2) hi ho

/-- **The pool is ready for the next dispatch at a link.** -/
theorem ready (h2 : 2 ≤ A.T) {rt' : Runtime} {n : Nat} {σ : RtState} {d : DataMem} (hl : Link rt' S n A m0 σ d)
    {lines : Nat → BitVec 64 × Nat} (hts : TlsScratch σ A.T A.tbs A.off lines d)
    (hln : ∀ i < A.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q → A.FreshN n m0 q) :
    ProverAsm.Statement.Commit.X64.PoolReady σ A.T A.p A.wp A.cell ⟨A.tbs, A.off, lines⟩ d := by
  refine poolReady_of_since (hpre.entry h2 .xor) (fun _ ↦ hpre.since h2 hl hln) hl.thr (fun b hb h1 h3 ↦ ?_) hts
    (fun _ ↦ ?_) fun q hq _ ↦ hl.same q (hpre.pub_not_may h2 ?_)
  · exact hl.liveKeep b hb ⟨(hpre.pro.pre.2.2.1.2.2 b hb).2.2.2.2.1, fun tb h ↦ h3 (hpre.rsBuf tb b h), fun _ ↦ h1⟩
  · obtain ⟨-, -, -, -, a, b, c, e, f, -⟩ := hl.pool h2
    exact ⟨a, b, c, hl.closed h2, e, f⟩
  · rcases hq with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr h))

/-- **The pool between two dispatches at a link.** -/
theorem pool_pre (h2 : 2 ≤ A.T) {rt' : Runtime} {n : Nat} {σ : RtState} {d : DataMem} (hl : Link rt' S n A m0 σ d) :
    PoolPre A.p A.wp A.T A.it A.cell σ d := by
  obtain ⟨lines, hts, -, hln⟩ := hl.scratch h2
  rw [hpre.it_tbs h2]
  exact (hpre.ready h2 hl hts hln).1.2.1 h2

/-- The pool's clauses of a link after a step that keeps what the pool's threads may write. -/
theorem pool_move (h2 : 2 ≤ A.T) {rt' : Runtime} {n : Nat} {σ : RtState} {d d' : DataMem}
    (hl : Link rt' S n A m0 σ d) (hk : Kept d d') (hX : ∀ q, A.PoolX m0.dmem q → d'.get? q = d.get? q)
    (hso : SameOutside m0.dmem d' (AppMay S A m0)) :
    PoolAt A.p A.wp A.T d' ∧ (∃ v, entryClosed ≤ v ∧ WordAt d' (A.p + BitVec.ofNat 64 poolEntry) 8 v) ∧
      ProverAsm.Runtime.Woken A.T A.wp A.σ0.thr m0.dmem d' ∧
      ∀ q, InRange A.wp workerBytes q → d'.get? q = m0.dmem.get? q := by
  have hP : ∀ q, InRange A.p poolBytes q → d'.get? q = d.get? q := fun q hq ↦ hX q (.inl ⟨h2, .inl hq⟩)
  have hA : ∀ q, InRange A.wp (workerBytes * A.T) q → d'.get? q = d.get? q := fun q hq ↦
    hX q (.inl ⟨h2, .inr (.inl hq)⟩)
  refine ⟨ProverX64V3Clmul.Trace.Append.PoolAt.of_agree (hl.pool h2) hk hP hA fun q hq ↦ ?_,
    closed_of_agree (hl.closed h2) hP, (hl.woken h2).trans (.of_kept hA),
    fun q hq ↦ (hA q (arr_zero h2 hq)).trans (hl.arr0 h2 q hq)⟩
  have h := hpre.pub_not_may h2 (.inl hq)
  exact (hso q h).trans (hl.same q h).symm

end AppendPre

end

/-! ## From a table's join to the next table's dispatch -/

section
variable [Host] {K0 : Nat} {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}

/-- A byte a step frees is in a live block. -/
theorem BHyp.freed_live {σ : RtState} {X : BCtx} {m : MachineData} (h : BHyp rt S σ X m) {q : BitVec 64}
    (hq : X.Freed q) : ∃ b ∈ σ.live, InRange b.1 b.2 q :=
  hq.elim (fun h1 ↦ ⟨_, h.dLive h1.1, h1.2⟩) fun h1 ↦ ⟨_, h.tLive h1.1, h1.2⟩

/-- **What a step keeps of the run's frame**: from a table's join's end `m` with `BJoin`'s facts,
to the end `d` of a step that writes `X.W1` and frees `X.Freed` (`between_spec`, `epilogue_spec`):
data memory kept, the workers' scratches, memory changed only where the run may, the runtime owning
only bytes it may have handed out, the entry's blocks the run keeps still live, what
the pool's threads may write as before the step. -/
theorem run_step (hpre : AppendPre rt S Sw Sd A m0) {n : Nat} {σ σ' : RtState} {X : BCtx}
    (hXF : X.F = A.F) {m d : MachineData} (hb : BHyp rt S σ X m) (hl : Link rt S n A m0 σ m.dmem)
    (hWs : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → 2 ≤ A.T →
      ∀ lines, TlsScratch σ A.T A.tbs A.off lines m.dmem → ∀ i < A.T,
        ¬ InScratch (scratchCell (A.tbs i) A.off) (lines i) q)
    (hWX : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → 2 ≤ A.T → ¬ A.PoolX m0.dmem q)
    (hWm : ∀ q, X.W q → AppMay S A m0 q) (hFr : ∀ q, X.Freed q → A.FreshN n m0 q)
    (hfr : KeccakGkr.Frame rt σ σ' (X.W1 S m) X.Freed m d) (hlive : σ'.live = X.liveAfter σ.live) :
    Kept m0.dmem d.dmem ∧ Scratches S n A m0 σ' d.dmem ∧ SameOutside m0.dmem d.dmem (AppMay S A m0) ∧
      (∀ q, σ'.own q → A.FreshN n m0 q) ∧ (∀ b ∈ A.σ0.live, A.KeepBlk b → b ∈ σ'.live) ∧
      (2 ≤ A.T → ∀ q, A.PoolX m0.dmem q → d.dmem.get? q = m.dmem.get? q) := by
  have hFF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hFlo := hFF.lo
  obtain ⟨-, -, -, hrsp0⟩ := hpre.pro.nums
  have hla0 : LiveApart A.σ0 m0.dmem := hpre.pro.pre.2.2.1
  have hown2 : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ X.Freed q → ¬ σ'.own q := fun q h1 h2 h3 ho ↦ by
    rcases hfr.2.2.2.2.1 q ho with h | h | h
    · exact h1 h
    · exact KeccakGkr.not_isNone_of_isSome h2 h
    · exact h3 h
  have hrspm : (rspOf m).toNat = A.F.toNat := by
    rw [show rspOf m = reg m .rsp from rfl, hb.rsp, hXF]
  have hscrN : ∀ q, scratch m (S + 8) q → A.F.toNat - (S + 8) ≤ q.toNat ∧ q.toNat < A.F.toNat := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff (by omega)] at hq; omega
  have hscr : ∀ q, scratch m (S + 8) q → low A.F S q := fun q hq ↦ by
    have := hscrN q hq
    have := hFF.lowBase
    have := hFF.hi
    unfold low
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  have hsame : ∀ q, ¬ σ.own q → ¬ X.W q → ¬ X.Freed q → ¬ scratch m (S + 8) q →
      (m.dmem.get? q).isSome → d.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    hfr.2.2.2.1 q fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · rcases h with h | h
        · exact h2 h
        · exact h4 h
      · exact h3 h
      · exact KeccakGkr.not_isNone_of_isSome h5 h
  refine ⟨fun q h ↦ hfr.1 q (hl.kept q h), fun h2 ↦ ?_, fun q hq ↦ ?_, fun q ho ↦ ?_, fun b hb0 hK ↦ ?_,
    fun h2 q hq ↦ hsame q (fun h ↦ hpre.x_fresh h2 hq n (hl.ownSub q h))
      (fun h ↦ hWX q (.inl ⟨h, hpre.x_it h2 hq⟩) h2 hq) (fun h ↦ hWX q (.inr h) h2 hq)
      (fun h ↦ hpre.x_frame h2 hq (.inl (hscr q h))) (hl.kept q (hpre.x_ok h2 hq).1)⟩
  · obtain ⟨lines, hts, hoff, hfr0⟩ := hl.scratch h2
    refine ⟨lines, fun i hi ↦ ?_, hoff, hfr0⟩
    obtain ⟨hsa, hlv, hdis, hco, htb, hth, hnl⟩ := hts i hi
    have hnW : ∀ q, InScratch (scratchCell (A.tbs i) A.off) (lines i) q → ¬ X.W q ∧ ¬ X.Freed q :=
      fun q hq ↦ ⟨fun h ↦ hWs q (.inl ⟨h, (hoff i hi q hq).2.2.2.2.1⟩) h2 lines hts i hi hq,
        fun h ↦ hWs q (.inr h) h2 lines hts i hi hq⟩
    have hcm : ∀ q, InRange (scratchCell (A.tbs i) A.off) scratchCellBytes q → (m.dmem.get? q).isSome :=
      fun q hq ↦ by rw [addr_of_sub (scratchCell (A.tbs i) A.off) q]; exact hsa.2.2.2.2.2.2.2.2.1 _ hq
    refine ⟨ScratchAt.of_agree (line := lines i) hsa hfr.1 fun q hq ↦ ?_, fun hpos ↦ ?_, hdis, fun q hq ↦ ?_,
      (congrFun hfr.threads.1 i).trans htb, fun q hq ↦ ?_, fun q hq b hb' hin ↦ ?_⟩
    · exact hsame q (hco q hq).1 (hnW q (.inl hq)).1 (hnW q (.inl hq)).2
        (fun h ↦ (hoff i hi q (.inl hq)).1 (hscr q h)) (hcm q hq)
    · rw [hlive]
      refine X.mem_liveAfter (hlv hpos) fun hpos' hf ↦ (hnW _ (.inr ?_)).2 hf
      simpa [InRange] using hpos'
    · exact ⟨hown2 q (hco q hq).1 (hcm q hq) (hnW q (.inl hq)).2, (hco q hq).2⟩
    · obtain ⟨h1, h3, h4⟩ := hth q hq
      exact ⟨hfr.1 q h1, hown2 q h3 h1 fun hf ↦
        let ⟨b, hb', hin⟩ := hb.freed_live hf; hnl q (.inr hq) b hb' hin, h4⟩
    · exact hnl q hq b (X.mem_of_liveAfter (hlive ▸ hb')) hin
  · refine (hfr.2.2.2.1 q fun h ↦ ?_).trans (hl.same q hq)
    rcases h with h | h | h | h
    · rcases hl.ownSub q h with (h | h | h) | ⟨t, -, h⟩
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inr (.inl (.inr (.inr ⟨h.1, h.2.imp fun _ h' ↦ ⟨h'.1, .inr h'.2⟩⟩))))))
      · exact hq (.inr (.inr (.inr (.inl (.inl ⟨t, .inr (.inl h)⟩)))))
    · rcases h with h | h
      · exact hq (hWm q h)
      · refine hq (.inr (.inr (.inl ?_)))
        have := hscrN q h
        rw [KeccakGkr.scratch_iff (by omega)]
        omega
    · rcases hFr q h with (h | h | h) | ⟨t, -, h⟩
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hq (.inr (.inr (.inr (.inl (.inr (.inr ⟨h.1, h.2.imp fun _ h' ↦ ⟨h'.1, .inr h'.2⟩⟩))))))
      · exact hq (.inr (.inr (.inr (.inl (.inl ⟨t, .inr (.inl h)⟩)))))
    · exact hq (.inr (.inl (KeccakGkr.isNone_of_kept hl.kept h)))
  · rcases hfr.2.2.2.2.1 q ho with h | h | h
    · exact hl.ownSub q h
    · exact .inl (.inr (.inl (KeccakGkr.isNone_of_kept hl.kept h)))
    · exact hFr q h
  · rw [hlive]
    refine X.mem_liveAfter (hl.liveKeep b hb0 hK) fun hpos hf ↦ ?_
    have hin : InRange b.1 b.2 b.1 := by simpa [InRange] using hpos
    rcases hFr _ hf with (h | h | ⟨h2, i, hi, h⟩) | ⟨t, -, hbuf⟩
    · exact not_own_of_live hla0 hb0 hin h
    · exact KeccakGkr.not_isNone_of_isSome (by
        have := (hla0.2.2 b hb0).1 0 hpos; rwa [add_ofNat_zero] at this) h
    · have hne : b ≠ lineBlock (A.lines0 i) := hK.2.2 h2 i hi
      have hl0 := (hpre.scr0 h2 i hi).2.1
      have hpl : 0 < (A.lines0 i).2 := by
        by_contra h0
        simp only [lineBlock, lineBytes] at h
        unfold InRange at h
        omega
      exact inRange_live_apart hla0 hb0 (hl0 hpl) hne hin h
    · -- An old chunks' buffer: a block live at the entry the run does not keep.
      obtain ⟨b', hb', hin'⟩ := hbuf
      obtain ⟨t', -, hbt⟩ := A.of_mem_Bd ((hpre.rtab t).bBuf b' hb')
      exact inRange_live_apart hla0 hb0 (hpre.pro.bLive b' (A.mem_Bd (Nat.zero_le _) hbt))
        (fun e ↦ hK.2.1 t (e ▸ hb')) hin hin'

/-- **The next table's hypotheses after the step**: from a table's join's end `m` (`BJoin`'s facts)
and the step's end (`BAt`), at the runtime the step leaves, the link before the next table and its
dispatch's hypotheses with the canonical ghosts. -/
theorem link_step (hpre : AppendPre rt S Sw Sd A m0) {tb : Tbl} (hk : tb ≠ .kec) {σ : RtState}
    {X : BCtx} (hXF : X.F = A.F) (hXsf : X.sf = A.sf) (hXtls : X.tls = A.it) {m : MachineData}
    (hb : BHyp rt S σ X m) (hl : Link rt S (tb.idx + 1) A m0 σ m.dmem)
    (hW : ∀ q, (X.W q ∧ ¬ InRange A.it 1 q) ∨ X.Freed q → ¬ upper A.F q ∧
      ((∀ t, tb.idx < t.idx → ¬ (A.g t).FP q) ∧ (2 ≤ A.T → ¬ A.PoolX m0.dmem q)) ∧
      (2 ≤ A.T → ∀ lines, TlsScratch σ A.T A.tbs A.off lines m.dmem → ∀ i < A.T,
        ¬ InScratch (scratchCell (A.tbs i) A.off) (lines i) q))
    (hWm : ∀ q, X.W q → AppMay S A m0 q) (hFr : ∀ q, X.Freed q → A.FreshN (tb.idx + 1) m0 q)
    {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (K0 + tb.bt.nxt))
    (hat : BAt rt S σ X m X.Freed (X.liveAfter σ.live) st1.data) :
    ∃ σ', KeccakGkr.Frame rt σ σ' (X.W1 S m) X.Freed m st1.data ∧ σ'.live = X.liveAfter σ.live ∧
      Link rt S tb.next.idx A m0 σ' st1.data.dmem ∧
      DEntry tb.next K0 rt S Sw Sd (A.dg tb.next st1.data) σ' st1 := by
  have hidx : tb.next.idx = tb.idx + 1 := tb.idx_next hk
  obtain ⟨⟨hrsp, hdf, hmem, ⟨σ', hfr, hlive⟩, -⟩, hrbx, hr14⟩ := hat
  set d := st1.data with hd
  obtain ⟨-, hF224, -, hrsp0⟩ := hpre.pro.nums
  have hFF : FrameFit S A.F := (hpre.thyp .xor).frame
  have hFhi := hFF.hi
  have hFlo := hFF.lo
  -- The entry's facts.
  have hsc0 : ∀ q, scratchRet m0 (S + 224) q → ¬ A.σ0.own q := hpre.pro.pre.2.2.2.1
  have hla0 : LiveApart A.σ0 m0.dmem := hpre.pro.pre.2.2.1
  have hKX : ∀ t q, (A.g t).K q → A.Kd .xor q := fun t q hq ↦ ⟨t, Nat.zero_le _, hq⟩
  have hKlow : ∀ t q, (A.g t).K q → ¬ low A.F S q := fun t q hq ↦ (hpre.thyp .xor).keepLow q (hKX t q hq)
  have hKmap : ∀ t q, (A.g t).K q → (m0.dmem.get? q).isSome := fun t q hq ↦
    (hpre.thyp .xor).keepMapped q (hKX t q hq)
  have hKown : ∀ t q, (A.g t).K q → ¬ A.σ0.own q := fun t q hq ↦ (hpre.k_off (hKX t q hq)).2
  -- The bytes of a worker's lines at the entry.
  have hL0 : ∀ q, (2 ≤ A.T ∧ ∃ i < A.T, InRange (lineBlock (A.lines0 i)).1 (lineBlock (A.lines0 i)).2 q) →
      LineOff S 0 A m0 q := fun q ⟨h2, i, hi, hin⟩ ↦ hpre.scratch h2 i hi q (.inr hin)
  -- The entry's stack, as numbers.
  have hlowN : ∀ q, low A.F S q ∨ upper A.F q →
      A.F.toNat - (S + 8) ≤ q.toNat ∧ q.toNat < A.F.toNat + 224 := fun q hq ↦ by
    rcases hq with hq | hq
    · have := low_nums hFF hq; omega
    · have := upper_nums hF224 hq; omega
  -- A byte the runtime cannot have handed out.
  have hnFresh : ∀ q, ¬ A.σ0.own q → (m0.dmem.get? q).isSome → (LineOff S 0 A m0 q → False) →
      ¬ A.Fresh m0 q := fun q h1 h2 h3 hf ↦ by
    rcases hf with hf | hf | hf
    · exact h1 hf
    · exact KeccakGkr.not_isNone_of_isSome h2 hf
    · exact h3 (hL0 q hf)
  have hlowF : ∀ q, low A.F S q ∨ upper A.F q → ¬ A.FreshN (tb.idx + 1) m0 q ∧ (m0.dmem.get? q).isSome :=
    fun q hq ↦ by
      have hn := hlowN q hq
      have hm := hpre.pro.mapped hn.1 hn.2
      have hsr : scratchRet m0 (S + 224) q := by
        rw [KeccakGkr.scratchRet_iff (by omega) (by omega)]; omega
      refine ⟨fun hf ↦ hf.elim (hnFresh q (hsc0 q hsr) hm fun h ↦ ?_) fun ⟨t, _, b, hb, hin⟩ ↦ ?_, hm⟩
      · rcases hq with hq | hq
        · exact h.1 hq
        · exact h.2.1 hq
      · -- An old chunks' buffer is live at the entry; the stack is in no live block.
        obtain ⟨t', -, hbt⟩ := A.of_mem_Bd ((hpre.rtab t).bBuf b hb)
        exact hpre.pro.stackLive q hsr ⟨b, hpre.pro.bLive b (A.mem_Bd (Nat.zero_le _) hbt), hin⟩
  have hKF : ∀ t q, tb.idx < t.idx → (A.g t).K q → ¬ A.FreshN (tb.idx + 1) m0 q := fun t q ht hq hf ↦
    hf.elim (hnFresh q (hKown t q hq) (hKmap t q hq) fun h ↦ h.2.2.1 t (Nat.zero_le _) hq)
      fun ⟨t', ht', hb⟩ ↦ hpre.kBuf t' t q (by omega) hq hb
  -- The step's effect on the runtime and on memory.
  have hkd : Kept m0.dmem d.dmem := fun q h ↦ hfr.1 q (hl.kept q h)
  have hown2 : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → ¬ X.Freed q → ¬ σ'.own q := fun q h1 h2 h3 ho ↦ by
    rcases hfr.2.2.2.2.1 q ho with h | h | h
    · exact h1 h
    · exact KeccakGkr.not_isNone_of_isSome h2 h
    · exact h3 h
  have hown3 : ∀ q, ¬ A.FreshN (tb.idx + 1) m0 q → (m0.dmem.get? q).isSome →
      ¬ σ.own q ∧ ¬ X.Freed q ∧ ¬ σ'.own q :=
    fun q h1 h2 ↦
    have hs : ¬ σ.own q := fun ho ↦ h1 (hl.ownSub q ho)
    have hf : ¬ X.Freed q := fun hf ↦ h1 (hFr q hf)
    ⟨hs, hf, hown2 q hs (hl.kept q h2) hf⟩
  have hrspm : (rspOf m).toNat = A.F.toNat := by
    rw [show rspOf m = reg m .rsp from rfl, hb.rsp, hXF]
  have hscrN : ∀ q, scratch m (S + 8) q → A.F.toNat - (S + 8) ≤ q.toNat ∧ q.toNat < A.F.toNat := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff (by omega)] at hq; omega
  have hscr : ∀ q, scratch m (S + 8) q → low A.F S q := fun q hq ↦ by
    have := hscrN q hq
    have := hFF.lowBase
    unfold low
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega
  have hsame : ∀ q, ¬ σ.own q → ¬ X.W q → ¬ X.Freed q → ¬ scratch m (S + 8) q →
      (m.dmem.get? q).isSome → d.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 h4 h5 ↦
    hfr.2.2.2.1 q fun h ↦ by
      rcases h with h | h | h | h
      · exact h1 h
      · rcases h with h | h
        · exact h2 h
        · exact h4 h
      · exact h3 h
      · exact KeccakGkr.not_isNone_of_isSome h5 h
  -- A later table's kept byte the step does not write: as before the step.
  have hKkeep : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).K q → ¬ X.W q → d.dmem.get? q = m.dmem.get? q :=
    fun t ht q hq hw ↦ by
      obtain ⟨hs, hf, -⟩ := hown3 q (hKF t q ht hq) (hKmap t q hq)
      exact hsame q hs hw hf (fun h ↦ hKlow t q hq (hscr q h)) (hl.kept q (hKmap t q hq))
  have hKown' : ∀ t q, tb.idx < t.idx → (A.g t).K q → ¬ σ'.own q := fun t q ht hq ↦
    (hown3 q (hKF t q ht hq) (hKmap t q hq)).2.2
  -- A later table's footprint: as before the step.
  have hFPkeep : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).FP q → d.dmem.get? q = m.dmem.get? q :=
    fun t ht q hq ↦ hKkeep t ht q (hpre.fpK t q hq) fun h ↦
      (hW q (.inl ⟨h, hpre.fpIt t q hq⟩)).2.1.1 t ht hq
  have hfp : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).FP q → d.dmem.get? q = m0.dmem.get? q := fun t ht q hq ↦
    (hFPkeep t ht q hq).trans (hl.fp t (by omega) q hq)
  -- The frame's words and the saved registers' words, kept.
  have hfw : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt m.dmem (slot A.F o) 8 v → WordAt d.dmem (slot A.F o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ hmem.frame _ (by rw [hXF]; exact slot_inRange (by omega) hFhi)
  have hup : ∀ q, upper A.F q → d.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    obtain ⟨hnf, hm0⟩ := hlowF q (.inr hq)
    obtain ⟨hs, hf, -⟩ := hown3 q hnf hm0
    have := upper_nums hF224 hq
    exact hsame q hs (fun h ↦ (hW q (.inl ⟨h, hpre.upper_not_it hq⟩)).1 hq) hf
      (fun h ↦ by have := hscrN q h; omega) (hl.kept q hm0)
  have hsv : PSaved A.F m0 d.dmem := by
    have hs := hl.saved
    have hw : ∀ {o v : Nat}, 168 ≤ o → o + 8 ≤ 224 → WordAt m.dmem (slot A.F o) 8 v →
        WordAt d.dmem (slot A.F o) 8 v := fun h1 h2 hw ↦ hw.of_agree fun i hi ↦ hup _ (upper_slot h1 (by omega))
    exact ⟨hw (by omega) (by omega) hs.rbx, hw (by omega) (by omega) hs.r12, hw (by omega) (by omega) hs.r13,
      hw (by omega) (by omega) hs.r14, hw (by omega) (by omega) hs.r15, hw (by omega) (by omega) hs.rbp,
      fun i hi ↦ (hup _ (upper_slot (by omega) (by omega))).trans (hs.ret i hi)⟩
  -- The link after the step.
  have hrun := run_step hpre hXF hb hl (fun q h ↦ (hW q h).2.2) (fun q h ↦ (hW q h).2.1.2) hWm hFr hfr hlive
  have hpl := fun h2 ↦ hpre.pool_move h2 hl hfr.1 (hrun.2.2.2.2.2 h2) hrun.2.2.1
  have hL : Link rt S (tb.idx + 1) A m0 σ' d.dmem := by
    refine
      { kept := hkd
        fp := fun t ht q hq ↦ hfp t (by omega) q hq
        own := fun t ht q hq ↦ hKown' t q (by omega) hq
        zLive := fun t ht q hz ⟨b, hb', hin⟩ ↦
          hl.zLive t ht q hz ⟨b, X.mem_of_liveAfter (hlive ▸ hb'), hin⟩
        bLive := fun t ht b hbB ↦ by
          rw [hlive]
          refine X.mem_liveAfter (hl.bLive t ht b hbB) fun hpos hf ↦ ?_
          obtain ⟨t', ht', hK⟩ := ((hpre.thyp t).bKeep b (A.mem_Bd (Nat.le_refl _) hbB)).2 0 hpos
          rw [add_ofNat_zero] at hK
          exact (hown3 _ (hKF t' _ (by omega) hK) (hKmap t' _ hK)).2.1 hf
        frame := fun q hq ↦ by
          obtain ⟨hnf, hm0⟩ := hlowF q hq
          exact ⟨(hown3 q hnf hm0).2.2, fun ⟨b, hb', hin⟩ ↦
            (hl.frame q hq).2 ⟨b, X.mem_of_liveAfter (hlive ▸ hb'), hin⟩⟩
        pool := fun h2 ↦ (hpl h2).1
        closed := fun h2 ↦ (hpl h2).2.1
        thr := ⟨hfr.threads.1.trans hl.thr.1, hfr.threads.2.trans hl.thr.2⟩
        woken := fun h2 ↦ (hpl h2).2.2.1
        arr0 := fun h2 ↦ (hpl h2).2.2.2
        saved := hsv
        wpp := fun h ↦ hfw (by omega) (hl.wpp h)
        wlast := fun h ↦ hfw (by omega) (hl.wlast h)
        wP := hfw (by omega) hl.wP
        scratch := hrun.2.1
        same := hrun.2.2.1
        ownSub := hrun.2.2.2.1
        liveKeep := hrun.2.2.2.2.1
        liveNew := fun b hb' hn q hq ↦ hl.liveNew b (X.mem_of_liveAfter (hlive ▸ hb')) hn q hq }
  -- The next table's hypotheses.
  have hlt : tb.idx < tb.next.idx := by omega
  have hle : tb.idx + 1 ≤ Tbl.kec.idx := by
    cases tb <;> first | exact absurd rfl hk | decide
  have hfp' := hfp tb.next hlt
  refine ⟨σ', hfr, hlive, hidx ▸ hL, ?_⟩
  unfold DEntry
  dsimp only [AGhost.dg]
  have hy := hpre.thyp tb.next
  refine ⟨{ hy with
      parts := hy.parts.of_agree fun q hq ↦ hfp' q (hpre.fpParts _ q hq)
      keepMapped := fun q hq ↦ hkd q (hy.keepMapped q hq) }, ?_, ?_, ?_, ?_, ?_⟩
  · -- The table's chunks.
    have ht := hpre.rtab tb.next
    have hhdr : ∀ i < 32, d.dmem.get? (A.sf + BitVec.ofNat 64 tb.next.H + BitVec.ofNat 64 i) =
        m0.dmem.get? (A.sf + BitVec.ofNat 64 tb.next.H + BitVec.ofNat 64 i) := fun i hi ↦
      hfp' _ (hpre.fpHdr _ _ (inRange_off0 hi (by decide)))
    exact { ht with
      vec := ⟨ht.vec.1.of_agree fun i hi ↦ hhdr i (by omega), ht.vec.2.of_agree fun i hi ↦ by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
        exact hhdr _ (by omega)⟩
      len := ht.len.of_agree fun i hi ↦ by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
        exact hhdr _ (by omega)
      ptrs := fun c hc ↦ (ht.ptrs c hc).of_agree fun i hi ↦ hfp' _ (hpre.fpPtrs _ c hc i hi) }
  · -- The sources.
    have hj := hpre.job tb.next
    have hBfit : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ A.Bd tb.next, InBlock b a n ∧
        OtherBlk tb.next (A.g tb.next).hc0 (A.g tb.next).c0 (A.g tb.next).cp0 b) → n < 2 ^ 64 :=
      fun ⟨b, hb', hi, _⟩ ↦ by
        obtain ⟨t, -, hbt⟩ := A.of_mem_Bd hb'
        obtain ⟨-, hnw, hne, -⟩ := hla0.2.2 b (hpre.pro.bLive b (A.mem_Bd (Nat.zero_le _) hbt))
        exact hi.lt hnw hne
    exact { hj with
      srcW := fun p hp c hc ↦ (hj.srcW p hp c hc).of_agree fun i hi ↦
        hfp' _ (hpre.fpSrc _ _ ⟨p, hp, c, hc, .inl (inRange_off0 (by omega) (by decide))⟩)
      rows := fun p hp c hc j hjj ↦ SrcRow.of_agree hp hc hjj (hBfit (hj.srcB p hp c hc))
        (hBfit (hj.offsB p hp c hc)) (hj.rows p hp c hc j hjj) fun q hq ↦ hfp' q (hpre.fpSrc _ q hq) }
  · -- The publication's.
    have he := hpre.pub tb.next
    have hit0 := hpre.it0
    have hitd : d.dmem.get? A.it = some 0 := by rw [← hXtls]; exact hmem.tls
    exact { he with
      pub := he.pub.of_agree (fun q hq ↦ by
          rcases hq with hq | hq | hq
          · exact hfp' q (hpre.fpPub _ q (.inl hq))
          · rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hq, hitd, hit0]
          · exact hfp' q (hpre.fpPub _ q (.inr hq)))
        he.pub.itOwn
      vt := he.vt.of_agree fun i hi ↦ hfp' _ (hpre.fpVt _ i hi)
      pool := fun h2 ↦ ⟨A.p, A.wp, { hpre.pool_pre h2 hL with own := fun q hq ↦
        (hpre.x_ok h2 (poolR_of_woken (hL.woken h2) (hL.arr0 h2) hq).toX).2.2.1 }, fun q hq ↦ ⟨h2, hq⟩, fun i hi hq ↦
        hpre.poolVt h2 _ i hi (poolR_of_woken (hL.woken h2) (hL.arr0 h2) hq).toX⟩ }
  · -- The pool's memory: kept by the dispatch, live, in none of its blocks.
    rintro q ⟨h2, hq⟩
    have hq0 := poolR_of_woken (hL.woken h2) (hL.arr0 h2) hq
    obtain ⟨b, hb, hin, hn⟩ := hpre.pool_live h2 hL hq0
    refine ⟨hpre.pool_kd h2 _ hq0, ⟨b, hb, hin⟩, fun b' hb' ↦ ?_⟩
    obtain ⟨t, ht, hbt⟩ := A.of_mem_Bd hb'
    exact notB_of_pool hfr.2.2.1 hb hin hn hb' (hL.bLive t (by omega) b' hbt)
  · -- The dispatch's entry.
    have hpp' : X.pp = (A.g tb.next).Q.pp := by
      rw [hpre.pp]
      apply BitVec.eq_of_toNat_eq
      have h1 := hb.wpp
      rw [hXF] at h1
      exact h1.2.symm.trans (hl.wpp hle).2
    have hlenE : ∀ i, A.sf + BitVec.ofNat 64 (tb.next.H + 24) + BitVec.ofNat 64 i =
        A.sf + BitVec.ofNat 64 tb.next.H + BitVec.ofNat 64 (24 + i) := fun i ↦ by
      rw [add_ofNat_add_ofNat, add_ofNat_add_ofNat, Nat.add_assoc]
    have hlenFP : ∀ i < 8, (A.g tb.next).FP (A.sf + BitVec.ofNat 64 (tb.next.H + 24) + BitVec.ofNat 64 i) :=
      fun i hi ↦ by rw [hlenE]; exact hpre.fpHdr _ _ (inRange_off0 (by omega) (by decide))
    have hent : (A.g tb.next).Q.ent (A.g tb.next).Q.P = A.Q0.ent A.Q0.P := by
      unfold Parts.ent; rw [hpre.pp, hpre.P]
    have htls := hb.wtls
    have hsf := hb.wsf
    rw [hXF] at htls hsf
    rw [hXtls] at htls
    rw [hXsf] at hsf
    refine ⟨?_, hrsp.trans hXF, hrbx.trans hXsf, hr14.trans hpp', hdf,
      (hpre.len _).of_agree fun i hi ↦ hfp' _ (hlenFP i hi), hpre.lenNw _,
      fun i hi hlow ↦ hKlow tb.next _ (hpre.fpK _ _ (hlenFP i hi)) hlow,
      by rw [hpre.P]; exact hfw (by omega) hl.wP, by rw [hent]; exact hfw (by omega) (hl.wlast hle),
      hfw (by omega) htls, hfw (by omega) hsf, by rw [hpre.pp]; exact hfw (by omega) (hl.wpp hle), ?_⟩
    · rw [hpc1, Tbl.bt_nxt tb hk]
      rfl
    exact
      { rt := hfr.rtAt
        live := fun b hb ↦ by simp [VecHdr.block] at hb
        cap := by simp
        lowOk := fun q hq ↦ ⟨hkd q (hlowF q (.inl hq)).2, (hL.frame q (.inl hq)).1,
          fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩
        keep := fun q ⟨t, ht, hK⟩ ↦ ⟨rfl, hKown' t q (by omega) hK, fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩
        kept := fun _ h ↦ h
        lowLive := fun q hq ↦ (hL.frame q (.inl hq)).2
        zLive := fun q ⟨t, ht, hz⟩ ↦ hL.zLive t (by omega) q hz
        bLive := fun b hb ↦ by
          obtain ⟨t, ht, hbt⟩ := A.of_mem_Bd hb
          exact hL.bLive t (by omega) b hbt
        laL := hfr.2.2.1
        liveL := fun _ h ↦ h
        ownL := fun _ h ↦ .inl h
        growL := fun _ h hn ↦ absurd h hn
        thr := ⟨rfl, rfl⟩
        freshT := fun q ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb
        same := fun _ _ ↦ rfl }

end

end

end ProverX64V3Clmul.Trace.Append
