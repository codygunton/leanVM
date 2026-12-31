module

public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.Topology.Read.Interrupted
public import ProverAsm.Runtime.X64.Topology.Read.IoCut

/-!
# The state of the functions that read a file into a `Vec`

`small_probe_read`, `default_read_to_end` and `read_to_string` of std grow a `Vec` through its header `v`, call `read`,
and on a failure ask `__errno_location` and, through the table in `OS_FUNCTIONS`, `is_interrupted`. So they share:

- `IoArgs`: the header, `OS_FUNCTIONS` and the ranges they only read, at a call; `Ent`: a function's entry;
- `St`: a state of the body, that is `Body` of `Topology/Body.lean` and the frame `Fr` of `HashSet/Kit.lean`, whose
  known words are `ex`. The frame is `F` bytes, `pu` the pushed registers;
- `St.step`: a walk, by its leaves (`Lf`); `St.call`: a call's return; `Ent.args`: the callee's `IoArgs`;
- `Rest`: how many more results std answers by the same call again (`Retries`), kept while the runtime's bytes are;
- `St.errno`, `St.intr`: the two calls after a failure.
-/

namespace ProverAsm.Runtime.Topo.Read

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)

@[expose] public section

/-- A label's address. -/
abbrev la [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- `OS_FUNCTIONS`. -/
abbrev osf [Kraken.Labels] : BitVec 64 := la hrkOsFunctions

/-- The ranges that every one of these functions only reads. -/
def ioRds [Kraken.Labels] : List Blk :=
  [(gotAddr "read", 8), (gotAddr "__errno_location", 8), (la hrkOsTable, 24)]

/-- What they find there. -/
structure IoWords [Kraken.Labels] (d : DataMem) : Prop where
  read : WordAt d (gotAddr "read") 8 (la "read").toNat
  errno : WordAt d (gotAddr "__errno_location") 8 (la "__errno_location").toNat
  intr : WordAt d (la hrkOsTable + 16#64) 8 (la hrkIsInterrupted).toNat

/-- The bytes they write: the header `v` and `OS_FUNCTIONS`. -/
def IoW [Kraken.Labels] (v p : BitVec 64) : Prop := InRange v 24 p ∨ InRange osf 8 p

/-- The same as ranges. -/
def ws [Kraken.Labels] (v : BitVec 64) : List Blk := [(v, 24), (osf, 8)]

/-- **What a call needs of these ranges**, `fds` the ones it reads besides `ioRds`. -/
structure IoArgs [Kraken.Labels] (σ : RtState) (S : Nat) (take : List Blk) (v : BitVec 64) (fds : List Blk)
    (m : MachineData) : Prop where
  out : OutOk σ S m v 24
  osf : OutOk σ S m Read.osf 8
  apart : Apart v 24 Read.osf 8
  rd : ∀ r ∈ ioRds ++ fds, 0 < r.2 ∧ CallerBytes σ S m r.1 r.2 ∧ Apart v 24 r.1 r.2 ∧
    Apart Read.osf 8 r.1 r.2
  off : ∀ r ∈ ws v ++ (ioRds ++ fds), ∀ i < r.2, ¬ InBlks take (r.1 + BitVec.ofNat 64 i)
  words : IoWords m.dmem

/-- **A function's entry**, which takes the blocks `take`; `R` the other live blocks. -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (v : BitVec 64)
    (fds R : List Blk) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 take m0
  live : σ0.live.Perm (take ++ R)
  io : IoArgs σ0 S take v fds m0

/-- The function's writes. -/
def Wr [Kraken.Labels] (S : Nat) (m0 : MachineData) (v p : BitVec 64) : Prop := scratch m0 S p ∨ IoW v p

/-- **A state of the body**, RSP `d` above the frame's base. -/
structure St [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (v : BitVec 64) (R : List Blk)
    (m0 : MachineData) (F : Nat) (pu : List (Reg64 × Nat)) (d : Nat) (σ : RtState) (L : List Blk)
    (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  body : Body rt σ0 take (Wr S m0 v) R m0 σ L m
  fr : Fr F d ex pu [] m0 m

/-- The environment of a walk, `Ys` its own ranges. -/
abbrev ienv [Kraken.Labels] (F : Nat) (m0 : MachineData) (v : BitVec 64) (Ys : List Blk) (m : MachineData)
    (ret : BitVec 64) : Env := wenv F m0 (ws v) (ioRds ++ Ys) m ret

/-- A range that a walk may read. -/
def Rdy [Kraken.Labels] (S : Nat) (m0 m : MachineData) (v : BitVec 64) (r : Blk) : Prop :=
  Win S m0 m r ∧ Apart v 24 r.1 r.2 ∧ Apart osf 8 r.1 r.2

/-- The offsets of the frame's kept words. -/
def kept (F : Nat) (pu : List (Reg64 × Nat)) (ex : List (Nat × BitVec 64)) : List Nat :=
  ex.map (·.1) ++ pu.map (·.2) ++ [F]

/-- The writes `lim` miss the kept words. -/
def missOk (F : Nat) (ks : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  ks.all fun o ↦ decide (o ≤ F) && lim.all fun q ↦ q.1 != 0 || decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

/-- The writes `lim` miss the header's word at `o`. -/
def vmiss (o : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ q.1 != 1 || decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)

/-- **What a leaf of a walk gives.** -/
structure Lf [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (v : BitVec 64) (R : List Blk)
    (m0 : MachineData) (F : Nat) (pu : List (Reg64 × Nat)) (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64))
    (env : Env) (m : MachineData) (lim : List (Nat × Nat × Nat)) (k : Nat) (lf : Leaf) (s : MachineState) :
    Prop where
  st : ∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) → St rt S σ0 take v R m0 F pu d σ L ex s.data
  hm : Match env lf.S s.data
  hc : CondsOk env lf.conds
  pc : lf.stop.Ok env k s
  within : ∀ lim', writesWithin lf.S lim' = true → SameOutside m.dmem s.data.dmem (InLim env lim')
  same : SameOutside m.dmem s.data.dmem (InLim env lim)

/-- What a leaf of the prologue gives. -/
structure Lf0 [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (v : BitVec 64) (R : List Blk)
    (m0 : MachineData) (F : Nat) (pu : List (Reg64 × Nat)) (env : Env) (lim : List (Nat × Nat × Nat)) (k : Nat)
    (lf : Leaf) (s : MachineState) : Prop where
  st : ∀ d : Nat, lf.S.reg .rsp = some (.ptr 0 (d : Int)) → pushedOk F pu lf.S = true →
    St rt S σ0 take v R m0 F pu d σ0 take [] s.data
  hm : Match env lf.S s.data
  hc : CondsOk env lf.conds
  pc : lf.stop.Ok env k s
  same : SameOutside m0.dmem s.data.dmem (InLim env lim)

/-- The runtime's own bytes are unchanged. -/
def OwnSame (σ : RtState) (m m' : MachineData) : Prop := ∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' F d d' : Nat} {σ0 σ σ' : RtState} {take L L' R tk gv fds Ys : List Blk}
  {v : BitVec 64} {m0 m m1 m2 : MachineData} {pu : List (Reg64 × Nat)} {ex ex' : List (Nat × BitVec 64)}
  {lim : List (Nat × Nat × Nat)} {ret : BitVec 64} {G : BitVec 64 → Prop}

theorem Ent.pre (he : Ent rt S σ0 take v fds R m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Ent.stk (he : Ent rt S σ0 take v fds R m0) : StackOk m0 S := he.ok.1.1.1

/-- **The bytes the function writes** are its own to write. -/
theorem Ent.wr (he : Ent rt S σ0 take v fds R m0) : WrOk σ0 take m0 (Wr S m0 v) := by
  have h1 := WrOk.of he.ok he.io.out (he.io.off (v, 24) List.mem_cons_self)
  have h2 := WrOk.of he.ok he.io.osf (he.io.off (osf, 8) (List.mem_cons_of_mem _ List.mem_cons_self))
  exact ⟨fun p hp ↦ hp.elim (fun h ↦ h1.1 p (.inl h)) fun h ↦ h.elim (fun h ↦ h1.1 p (.inr h)) fun h ↦ h2.1 p (.inr h),
    fun l hl i hi hp ↦ hp.elim (fun h ↦ h1.2 l hl i hi (.inl h)) fun h ↦
      h.elim (fun h ↦ h1.2 l hl i hi (.inr h)) fun h ↦ h2.2 l hl i hi (.inr h)⟩

theorem mem_ws {r : Blk} (h : r ∈ ws v) : r = (v, 24) ∨ r = (osf, 8) := by
  rwa [ws, List.mem_cons, List.mem_singleton] at h

/-- The ranges the function writes, for a walk. -/
theorem Ent.ws_win (he : Ent rt S σ0 take v fds R m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) : ∀ w ∈ ws v, Win S m0 m w :=
  fun w hw ↦ by
    rcases mem_ws hw with rfl | rfl
    · exact caller_kept hk he.io.out.1 (he.io.off (v, 24) List.mem_cons_self) (Nat.succ_pos 23)
    · exact caller_kept hk he.io.osf.1 (he.io.off (osf, 8) (List.mem_cons_of_mem _ List.mem_cons_self)) (Nat.succ_pos 7)

/-- A range it only reads. -/
theorem Ent.rdy (he : Ent rt S σ0 take v fds R m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) {r : Blk} (hr : r ∈ ioRds ++ fds) :
    Rdy S m0 m v r :=
  let ⟨h1, h2, h3, h4⟩ := he.io.rd r hr
  ⟨caller_kept hk h2 (he.io.off r (List.mem_append_right _ hr)) h1, h3, h4⟩

/-- A GOT slot of the runtime's. -/
theorem Ent.slot (he : Ent rt S σ0 take v fds R m0) (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) {l : Label} (hl : l ∈ runtimeSyms) :
    Rdy S m0 m v (gotAddr l, 8) :=
  ⟨slot_taken hk he.ok hl, slot_apart he.pre he.io.out (Nat.succ_pos 23) hl,
    slot_apart he.pre he.io.osf (Nat.succ_pos 7) hl⟩

/-- **The thread's `errno`**, which is the runtime's. -/
theorem Ent.errno (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) {e : BitVec 64}
    (h : ErrnoOwned σ m.dmem e) : Rdy S m0 m v (e, 4) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hz : ∀ i < 4, Zone σ0 take m0 (e + BitVec.ofNat 64 i) := fun i hi ↦ hB.own _ (h3 i hi)
  have ha : ∀ a n, 0 < n → NoWrap a n → (∀ p, InRange a n p → Wr S m0 v p) → Apart a n e 4 := fun a n hn hw hin ↦
    (apart_of_off (Nat.succ_pos 3) hn h2 hw fun i hi hp ↦ (he.wr.1 _ (hin _ hp)).2 (hz i hi)).symm
  exact ⟨⟨Nat.succ_pos 3, h1, h2, fun i hi hs ↦ zone_off_stack he.pre he.ok.2.2 hs (hz i hi)⟩,
    ha v 24 (Nat.succ_pos 23) he.io.out.1.2.1 fun _ h ↦ .inr (.inl h),
    ha osf 8 (Nat.succ_pos 7) he.io.osf.1.2.1 fun _ h ↦ .inr (.inr h)⟩

/-- What a walk writes is the function's. -/
theorem Ent.lim_wr (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S) (hl : limOk F [24, 8] lim = true) {p : BitVec 64}
    (hp : InLim (ienv F m0 v Ys m ret) lim p) : Wr S m0 v p := by
  rcases inLim (Ws := ws v) hl hp with h | ⟨w, hw, h⟩
  · have h1 := he.stk.1
    refine .inl ((scratch_iff h1).mpr ?_)
    rw [fr_toNat he.stk hF] at h
    omega
  · rcases mem_ws hw with rfl | rfl
    · exact .inr (.inl ((Sym.inRange_iff he.io.out.1.2.1).mpr h))
    · exact .inr (.inr ((Sym.inRange_iff he.io.osf.1.2.1).mpr h))

/-- The bytes the function writes are never the runtime's. -/
theorem Ent.not_own (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) {p : BitVec 64}
    (hp : Wr S m0 v p) : ¬ σ.own p := fun h ↦ (he.wr.1 p hp).2 (hB.own p h)

/-- A range the function only reads, outside its zone and its writes. -/
theorem Ent.still (he : Ent rt S σ0 take v fds R m0) {r : Blk} (hr : r ∈ ioRds ++ fds) {i : Nat} (hi : i < r.2) :
    ¬ Zone σ0 take m0 (r.1 + BitVec.ofNat 64 i) ∧ ¬ Wr S m0 v (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, h2, h3, h4⟩ := he.io.rd r hr
  have hin := inRange_at h2.2.1 hi
  refine ⟨not_zone h2 (he.io.off r (List.mem_append_right _ hr)) i hi, fun h ↦ ?_⟩
  rcases h with h | h | h
  · refine (h2.2.2 i hi).2 ?_
    rw [scratch_iff he.stk.1] at h
    rw [scratchRet_iff he.stk.1 he.stk.2.1]
    omega
  · exact not_inRange_of_apart he.io.out.1.2.1 h2.2.1 h3 h hin
  · exact not_inRange_of_apart he.io.osf.1.2.1 h2.2.1 h4 h hin

/-- A word of such a range is there throughout. -/
theorem Ent.word (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) {r : Blk}
    (hr : r ∈ ioRds ++ fds) {o n x : Nat} (ho : o + n ≤ r.2) (h : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n x) :
    WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n x := by
  have hs := fun i (hi : i < n) ↦ he.still hr (show o + i < r.2 by omega)
  refine hB.word h (fun i hi ↦ ?_) fun i hi ↦ ?_ <;> rw [addr_add]
  · exact (hs i hi).1
  · exact (hs i hi).2

theorem Ent.words (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) :
    IoWords m.dmem := by
  have h0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have hw := he.io.words
  have h1 := he.word hB (r := (gotAddr "read", 8)) (by simp [ioRds]) (o := 0) (n := 8) (Nat.le_refl 8)
    (by rw [h0]; exact hw.read)
  have h2 := he.word hB (r := (gotAddr "__errno_location", 8)) (by simp [ioRds]) (o := 0) (n := 8) (Nat.le_refl 8)
    (by rw [h0]; exact hw.errno)
  rw [h0] at h1 h2
  exact ⟨h1, h2, he.word hB (r := (la hrkOsTable, 24)) (by simp [ioRds]) (o := 16) (n := 8) (Nat.le_refl 24) hw.intr⟩

theorem ioKn_ok (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) :
    ∀ w ∈ ioKn, ∀ i < w.n, m.dmem.get? ((ienv F m0 v Ys m ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (ienv F m0 v Ys m ret)) i) := by
  have hw := he.words hB
  have h0 : ∀ {b x : BitVec 64}, WordAt m.dmem b 8 x.toNat → ∀ i < 8,
      m.dmem.get? (b + BitVec.ofNat 64 (0 + i)) = some (byteOf x i) := fun {b x} h ↦ by
    refine WordAt.bytes ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h
  intro w hm
  simp only [ioKn, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact h0 hw.read
  · exact h0 hw.errno
  · exact WordAt.bytes (o := 16) hw.intr

/-- **A walk's writes keep the frame's words that they miss.** -/
theorem fr_miss (h : Fr F d ex pu [] m0 m) (h0 : StackOk m0 S) (hF : F ≤ S) (hW : ∀ w ∈ ws v, Win S m0 m w)
    {S1 : SState} (hm : Match (ienv F m0 v Ys m ret) S1 m1)
    (hs : SameOutside m.dmem m1.dmem (InLim (ienv F m0 v Ys m ret) lim)) (hl : limOk F [24, 8] lim = true)
    (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk F (kept F pu ex') lim = true)
    (h1 : S1.reg .rsp = some (.ptr 0 (d' : Int))) : Fr F d' ex' pu [] m0 m1 := by
  refine ⟨(hm.regs .rsp _ h1).trans (eval_ptr (sz := F + 8) rfl d'), fun q hq ↦ ?_, fun _ hr ↦ (nomatch hr),
    hm.df.trans h.df⟩
  have hq0 : q ∈ ex ++ svOf F m0 pu := by
    rw [List.mem_append] at hq ⊢
    exact hq.imp (hsub q) id
  have hq1 : q.1 ∈ kept F pu ex' := by
    simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
    simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
    rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
    · exact .inl (.inl ⟨q, hq, rfl⟩)
    · exact .inl (.inr ⟨x, hx, rfl⟩)
    · exact .inr rfl
  have h2 := List.all_eq_true.mp hms _ hq1
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h2
  obtain ⟨h2, h3⟩ := h2
  refine (h.saved q hq0).of_agree fun i hi ↦ hs _ fun ⟨w, hw, b, sz, hb, h4, h5⟩ ↦ ?_
  rw [addr_add] at h4 h5
  have h6 := h3 w hw
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h6
  by_cases hz : w.1 = 0
  · rw [hz] at hb
    have hb' : some (fr F m0, F + 8) = some (b, sz) := hb
    cases hb'
    rw [fr_off h0 hF (by omega), fr_toNat h0 hF] at h4 h5
    omega
  · -- A written range, off the stack.
    have h7 : InLim (ienv F m0 v Ys m ret) [w] (fr F m0 + BitVec.ofNat 64 (q.1 + i)) :=
      ⟨w, List.mem_singleton_self _, b, sz, hb, h4, h5⟩
    have h8 : limOk 0 ((ws v).map (·.2)) [w] = true := by
      have h9 := List.all_eq_true.mp hl w hw
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h9
      simp only [limOk, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      exact .inr (h9.resolve_left fun h ↦ hz h.1)
    rcases inLim h8 h7 with h | ⟨w', hw', h⟩
    · omega
    · exact win_off (hW w' hw') (frame_scr h0 hF (by omega)) h

/-- **A word of the header that a walk's writes miss.** -/
theorem Ent.vword (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S)
    (hs : SameOutside m.dmem m1.dmem (InLim (ienv F m0 v Ys m ret) lim)) (hl : limOk F [24, 8] lim = true) {o x : Nat}
    (ho : o + 8 ≤ 24) (hms : vmiss o lim = true) (h : WordAt m.dmem (v + BitVec.ofNat 64 o) 8 x) :
    WordAt m1.dmem (v + BitVec.ofNat 64 o) 8 x := by
  refine h.of_agree fun i hi ↦ hs _ fun ⟨q, hq, b, sz, hb, h4, h5⟩ ↦ ?_
  rw [addr_add] at h4 h5
  have hv := he.io.out.1.2.1
  have hn : (v + BitVec.ofNat 64 (o + i)).toNat = v.toNat + (o + i) := by
    unfold NoWrap at hv
    exact toNat_add_of_lt (by omega)
  have h6 := List.all_eq_true.mp hms q hq
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h6
  by_cases h1 : q.1 = 1
  · rw [h1] at hb
    have hb' : some (v, 24) = some (b, sz) := hb
    cases hb'
    omega
  · have h7 : InLim (ienv F m0 v Ys m ret) [q] (v + BitVec.ofNat 64 (o + i)) :=
      ⟨q, List.mem_singleton_self _, b, sz, hb, h4, h5⟩
    have h9 := List.all_eq_true.mp hl q hq
    have h8 : limOk F ((ws v).map (·.2)) [q] = true := by
      simp only [limOk, List.all_cons, List.all_nil, Bool.and_true]
      exact h9
    by_cases h0 : q.1 = 0
    · rw [h0] at hb
      have hb' : some (fr F m0, F + 8) = some (b, sz) := hb
      cases hb'
      simp only [h0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h9
      have h10 := he.stk.1
      refine (he.io.out.1.2.2 (o + i) (by omega)).2 ((scratchRet_iff h10 he.stk.2.1).mpr ?_)
      rw [fr_toNat he.stk hF] at h4 h5
      omega
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_cons,
        List.length_nil] at h9
      obtain ⟨⟨-, h9⟩, h11⟩ := h9.resolve_left fun h ↦ h0 h.1
      obtain h2 : q.1 = 2 := by omega
      rw [h2] at hb h11
      have hb' : some (osf, 8) = some (b, sz) := hb
      cases hb'
      have h12 := he.io.apart
      unfold Apart at h12
      have h13 : q.2.2 ≤ 8 := h11
      omega

/-- The header, kept by a walk that does not write it. -/
theorem Ent.vkeep (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S)
    (hs : SameOutside m.dmem m1.dmem (InLim (ienv F m0 v Ys m ret) lim)) (hl : limOk F [24, 8] lim = true)
    {p : BitVec 64} {cap len : Nat} (hms : (vmiss 0 lim && vmiss 8 lim && vmiss 16 lim) = true)
    (h : VecAt m.dmem v p cap len) : VecAt m1.dmem v p cap len := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Bool.and_eq_true] at hms
  have h5 := he.vword hF hs hl (o := 0) (x := cap) (by decide) hms.1.1 (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h1)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h5
  exact ⟨h5, he.vword hF hs hl (o := 8) (by decide) hms.1.2 h2, he.vword hF hs hl (o := 16) (by decide) hms.2 h3, h4⟩

/-! ## A call -/

omit [Kraken.Labels] in
/-- A part of the caller's bytes. -/
theorem callerBytes_sub {a : BitVec 64} {n o k : Nat} (h : CallerBytes σ S m a n) (hk : 0 < k) (ho : o + k ≤ n) :
    CallerBytes σ S m (a + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [addr_add]
    exact h1 _ (by omega)
  · unfold NoWrap at h2 ⊢
    rw [toNat_add_of_lt (by omega)]
    omega
  · rw [addr_add]
    exact h3 _ (by omega)

theorem St.rsp0 (h : St rt S σ0 take v R m0 F pu 0 σ L ex m) : rspOf m = HashSet.fr F m0 := h.fr.rsp0

/-- **A callee's entry.** -/
theorem St.callPre (h : St rt S σ0 take v R m0 F pu 0 σ L ex m) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    (h16 : F % 16 = 0) : CallPre rt S' σ m := by
  refine ⟨h.body.rtPre he.pre he.ok.2.2 h.rsp0 hS, h.fr.df, ?_⟩
  have h1 := he.stk.1
  have h2 := he.ok.1.2.2
  rw [h.rsp0, fr_toNat he.stk (by omega)]
  omega

theorem St.callOk (h : St rt S σ0 take v R m0 F pu 0 σ L ex m) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    (h16 : F % 16 = 0) (hL : L.Perm (tk ++ L')) : CallOk rt S' σ tk m :=
  h.body.callOk he.ok h.rsp0 hS h16 h.fr.df hL

/-- **The callee's ranges**, whatever it takes of the function's blocks. -/
theorem Ent.args (he : Ent rt S σ0 take v fds R m0) (h : St rt S σ0 take v R m0 F pu 0 σ L ex m) (hS : F + S' ≤ S) :
    IoArgs σ S' L v fds m := by
  have hcb : ∀ {a n}, CallerBytes σ0 S m0 a n → (∀ i < n, ¬ InBlks take (a + BitVec.ofNat 64 i)) →
      CallerBytes σ S' m a n := fun hc ht ↦ h.body.callerBytes he.pre h.rsp0 hS hc ht
  refine ⟨⟨hcb he.io.out.1 (he.io.off (v, 24) List.mem_cons_self), he.io.out.2⟩,
    ⟨hcb he.io.osf.1 (he.io.off (osf, 8) (List.mem_cons_of_mem _ List.mem_cons_self)), he.io.osf.2⟩, he.io.apart,
    fun r hr ↦ ?_, fun r hr i hi hb ↦ ?_, he.words h.body⟩
  · obtain ⟨h1, h2, h3, h4⟩ := he.io.rd r hr
    exact ⟨h1, hcb h2 (he.io.off r (List.mem_append_right _ hr)), h3, h4⟩
  · have hz := h.body.zone _ hb
    rcases List.mem_append.mp hr with hr | hr
    · rcases mem_ws hr with rfl | rfl
      · exact (he.wr.1 _ (.inr (.inl (inRange_at he.io.out.1.2.1 hi)))).2 hz
      · exact (he.wr.1 _ (.inr (.inr (inRange_at he.io.osf.1.2.1 hi)))).2 hz
    · exact (he.still hr hi).1 hz

/-- A callee's stack is the function's. -/
theorem St.scr (h : St rt S σ0 take v R m0 F pu 0 σ L ex m) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    {p : BitVec 64} (hp : scratch m S' p) : scratch m0 S p := by
  have h1 := he.stk.1
  have h2 := fr_toNat he.stk (show F ≤ S by omega)
  rw [scratch_iff (by rw [h.rsp0]; omega), h.rsp0, h2] at hp
  rw [scratch_iff h1]
  omega

/-- Bytes of the frame. -/
theorem Ent.frame_wr (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S) {o n : Nat} (hn : o + n ≤ F) {p : BitVec 64}
    (hp : InRange (fr F m0 + BitVec.ofNat 64 o) n p) : scratch m0 S p := by
  have h1 := he.stk.1
  have h2 := he.stk.2.1
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  rw [addr_add, scratch_iff h1, fr_off he.stk hF (by omega)]
  omega

/-- Two pieces of the frame with no byte in common. -/
theorem Ent.frame_miss (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S) {a n o : Nat} (hn : a + n ≤ F + 8)
    (ho : o < F + 8) (h : o < a ∨ a + n ≤ o) :
    ¬ InRange (fr F m0 + BitVec.ofNat 64 a) n (fr F m0 + BitVec.ofNat 64 o) := fun hp ↦ by
  obtain ⟨i, hi, hq⟩ := inRange_off hp
  have h1 := fr_off he.stk hF ho
  have h2 := fr_off he.stk hF (o := a + i) (by omega)
  rw [addr_add] at hq
  rw [hq, h2] at h1
  omega

/-- **Bytes of the frame handed to a callee.** -/
theorem St.outOk (h : St rt S σ0 take v R m0 F pu 0 σ L ex m) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    {o n : Nat} (h8 : 8 ≤ o) (h0 : 0 < n) (hn : o + n ≤ F + 8) : OutOk σ S' m (HashSet.fr F m0 + BitVec.ofNat 64 o) n :=
  (frame_out h.body he.pre he.ok.2.2 h.rsp0 hS h8 h0 hn).1

/-- **A call's return**: the callee takes the blocks `tk` of `L`, gives `gv` and writes `G`, which misses the words
`ex'` that are kept. -/
theorem St.call (h : St rt S σ0 take v R m0 F pu 0 σ L ex m1) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hr : rspOf m2 = rspOf m1 + 8#64) (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p → Wr S m0 v p ∨ InBlks L p) (hsub : ∀ q ∈ ex', q ∈ ex)
    (hks : (kept F pu ex').all (fun o ↦ decide (8 ≤ o) && decide (o ≤ F)) = true)
    (hGf : ∀ o ∈ kept F pu ex', ∀ i < 8, ¬ G (HashSet.fr F m0 + BitVec.ofNat 64 (o + i))) :
    St rt S σ0 take v R m0 F pu 8 σ' (gv ++ L') ex' m2 := by
  have htk : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  refine ⟨h.body.call e hL fun p hp ↦ hp.elim (hG p) fun h' ↦ .inl (.inl (h.scr he hS h')),
    ⟨?_, fun q hq ↦ ?_, fun r hr ↦ (nomatch hr), e.df⟩⟩
  · rw [hr, h.rsp0]
  · have hq0 : q ∈ ex ++ svOf F m0 pu := by
      rw [List.mem_append] at hq ⊢
      exact hq.imp (hsub q) id
    have hq1 : q.1 ∈ kept F pu ex' := by
      simp only [svOf, List.mem_append, List.mem_map, List.mem_singleton] at hq
      simp only [kept, List.mem_append, List.mem_map, List.mem_singleton]
      rcases hq with hq | ⟨x, hx, rfl⟩ | rfl
      · exact .inl (.inl ⟨q, hq, rfl⟩)
      · exact .inl (.inr ⟨x, hx, rfl⟩)
      · exact .inr rfl
    have h2 := List.all_eq_true.mp hks _ hq1
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
    refine (h.fr.saved q hq0).of_agree fun i hi ↦ e.post.2.2.2.1 _ ?_
    rw [addr_add]
    exact call_avoid h.body he.pre he.ok.2.2 h.rsp0 hS htk (by omega) (by omega) (hGf _ hq1 i hi)

/-- **A word of the header through a call** that does not write it. -/
theorem St.vcall (h : St rt S σ0 take v R m0 F pu 0 σ L ex m1) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hL : L.Perm (tk ++ L')) {o x : Nat} (ho : o + 8 ≤ 24)
    (hG : ∀ i < 8, ¬ G (v + BitVec.ofNat 64 (o + i))) (hw : WordAt m1.dmem (v + BitVec.ofNat 64 o) 8 x) :
    WordAt m2.dmem (v + BitVec.ofNat 64 o) 8 x := by
  have ha := he.args h hS
  refine e.word (h.body.rtPre he.pre he.ok.2.2 h.rsp0 hS) (callerBytes_sub ha.out.1 (by decide) ho)
    (fun i hi ↦ ?_) (fun i hi hb ↦ ?_) hw
  · rw [addr_add]
    exact hG i hi
  · rw [addr_add] at hb
    obtain ⟨b, hb, hp⟩ := hb
    exact ha.off (v, 24) List.mem_cons_self (o + i) (show o + i < 24 by omega)
      ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩

/-- The whole header. -/
theorem St.vkeep (h : St rt S σ0 take v R m0 F pu 0 σ L ex m1) (he : Ent rt S σ0 take v fds R m0) (hS : F + S' ≤ S)
    (e : Eff rt S' σ σ' G tk gv m1 m2) (hL : L.Perm (tk ++ L')) {p : BitVec 64} {cap len : Nat}
    (hG : ∀ i < 24, ¬ G (v + BitVec.ofNat 64 i)) (hw : VecAt m1.dmem v p cap len) : VecAt m2.dmem v p cap len := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have h5 := h.vcall he hS e hL (o := 0) (x := cap) (by decide) (fun i hi ↦ hG _ (by omega)) (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h1)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h5
  exact ⟨h5, h.vcall he hS e hL (o := 8) (by decide) (fun i hi ↦ hG _ (by omega)) h2,
    h.vcall he hS e hL (o := 16) (by decide) (fun i hi ↦ hG _ (by omega)) h3, h4⟩

/-- A frame's range holds no byte of the header. -/
theorem Ent.vframe (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S) {o n : Nat} (hn : o + n ≤ F + 8) {i : Nat}
    (hi : i < 24) : ¬ InRange (fr F m0 + BitVec.ofNat 64 o) n (v + BitVec.ofNat 64 i) := fun hp ↦ by
  obtain ⟨j, hj, hq⟩ := inRange_off hp
  rw [addr_add] at hq
  exact (he.io.out.1.2.2 i hi).2 (hq ▸ frame_scr he.stk hF (by omega))

/-- The header and `OS_FUNCTIONS` are off the frame. -/
theorem Ent.iow_frame (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S) {o : Nat} (ho : o < F + 8) :
    ¬ IoW v (fr F m0 + BitVec.ofNat 64 o) := fun h ↦ by
  have hs := frame_scr he.stk hF ho
  rcases h with h | h
  · obtain ⟨i, hi, hq⟩ := inRange_off h
    exact (he.io.out.1.2.2 i hi).2 (hq ▸ hs)
  · obtain ⟨i, hi, hq⟩ := inRange_off h
    exact (he.io.osf.1.2.2 i hi).2 (hq ▸ hs)

/-- A byte of the function's blocks is off its stack and its written ranges. -/
theorem Ent.blk_off (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) {p : BitVec 64}
    (hp : InBlks L p) : ¬ scratchRet m0 S p ∧ ¬ IoW v p :=
  ⟨fun h ↦ zone_off_stack he.pre he.ok.2.2 h (hB.zone p hp), fun h ↦ (he.wr.1 p (.inr h)).2 (hB.zone p hp)⟩

/-! ## Numbers -/

/-- A flag stored in AL and tested. -/
theorem al_test {env : Env} {a : Sym} {c : SBool} : (SBool.cmp .eq .W8 (.bin .and .W8
    (.bin .merge .W8 a (.ite c (.lit 1) (.lit 0))) (.bin .merge .W8 a (.ite c (.lit 1) (.lit 0)))) (.lit 0)).eval env =
      !c.eval env := by
  have h : (Sym.bin .merge .W8 a (.ite c (.lit 1) (.lit 0))).eval env =
      (a.eval env).replaceLow (((Sym.ite c (.lit 1) (.lit 0)).eval env).setWidth 8) := rfl
  rw [zero8, h, setWidth_replaceLow]
  cases hc : c.eval env
  · rw [HashSet.ite_false hc]
    exact show decide ((BitVec.ofNat 64 0).setWidth 8 = 0#8) = true by decide
  · rw [HashSet.ite_true hc]
    exact show decide ((BitVec.ofNat 64 1).setWidth 8 = 0#8) = false by decide

/-- The lowest bit's test, on the two results `0` and `1`. -/
theorem bit_test {env : Env} {a : Sym} : (a.eval env = 0#64 →
      (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 1)) (.lit 0)).eval env = true) ∧
    (a.eval env = 1#64 → (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 1)) (.lit 0)).eval env = false) := by
  have h : (SBool.cmp .eq .W8 (.bin .and .W8 a (.lit 1)) (.lit 0)).eval env =
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (a.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) := rfl
  rw [h]
  exact ⟨fun h ↦ by rw [h]; decide +kernel, fun h ↦ by rw [h]; decide +kernel⟩

/-- The smaller of two values, as `cmovae` computes it. -/
theorem pick {env : Env} {a b : Sym} :
    ((Sym.ite (.not (.cmp .ult .W64 a b)) b a).eval env).toNat ≤ (a.eval env).toNat ∧
      (0 < (a.eval env).toNat → 0 < (b.eval env).toNat →
        0 < ((Sym.ite (.not (.cmp .ult .W64 a b)) b a).eval env).toNat) := by
  cases h : (SBool.not (.cmp .ult .W64 a b)).eval env
  · rw [HashSet.ite_false h]
    exact ⟨Nat.le_refl _, fun h _ ↦ h⟩
  · rw [HashSet.ite_true h]
    exact ⟨HashSet.le64 (HashSet.not_true h), fun _ h ↦ h⟩

omit [Kraken.Labels] in
/-- `errno`, as the code hands it on: sign-extended, then its low half. -/
theorem errno_four {d : DataMem} {e : BitVec 64} (h : ((((((BitVec.ofNat 64 (wordOf d e 4)).setWidth 32).signExtend
    64).setWidth 32).setWidth 64).setWidth 32) = 4#32) : Interrupted d e := by
  have h1 := low_sext (BitVec.ofNat 64 (wordOf d e 4))
  rw [BitVec.setWidth_eq] at h1
  have h2 := congrArg BitVec.toNat (h1.symm.trans h)
  have h3 : wordOf d e 4 < 2 ^ 32 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
  have h4 : (4#32).toNat = 4 := rfl
  unfold Interrupted
  omega

/-- `errno`, loaded and sign-extended. -/
theorem errno_load {env : Env} {r : Nat} {e : BitVec 64} (h1 : env.base r = e)
    (h2 : Mapped env.mem0 e 4) : (Sym.un (.sext .W32) .W64 (.load r 0 4)).eval env =
      ((BitVec.ofNat 64 (wordOf env.mem0 e 4)).setWidth 32).signExtend 64 := by
  have h3 : (Sym.load r 0 4).eval env = BitVec.ofNat 64 (wordOf env.mem0 e 4) :=
    load_word (by rw [h1]; exact BitVec.add_zero e) (wordAt_self h2)
  show UnOp.apply (.sext .W32) .W64 ((Sym.load r 0 4).eval env) = _
  rw [h3]
  exact BitVec.setWidth_eq _

/-- `OS_FUNCTIONS` holds what the code found there. -/
theorem osf_tab {env : Env} (h1 : env.base 2 = osf) (h2 : Mapped env.mem0 osf 8)
    (h : (Sym.load 2 0 8).eval env = la hrkOsTable) : WordAt env.mem0 osf 8 (la hrkOsTable).toNat := by
  have h3 : (Sym.load 2 0 8).eval env = BitVec.ofNat 64 (wordOf env.mem0 osf 8) :=
    load_word (by rw [h1]; exact BitVec.add_zero osf) (wordAt_self h2)
  have h4 : wordOf env.mem0 osf 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  rw [← h, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4]
  exact wordAt_self h2

omit [Kraken.Labels] in
/-- A word below a sum that does not wrap. -/
theorem lit_nat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [Kraken.Labels] in
/-- The word of all ones, its literal taken as `N`. -/
theorem ofNat_neg1 {N : Nat} (hN : N + 1 = 2 ^ 64) : BitVec.ofNat 64 N = -1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
/-- A difference of two words. -/
theorem toNat_sub_of_le' {x y : BitVec 64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  have := y.isLt
  omega

/-! ## The runtime's bytes -/

omit [Kraken.Labels] in
theorem OwnSame.trans (h1 : OwnSame σ m m1) (h2 : OwnSame σ m1 m2) : OwnSame σ m m2 :=
  fun p hp ↦ (h2 p hp).trans (h1 p hp)

/-- **`read`'s return**, or another call's that std may repeat: its effect, and that a result std repeats uses one up.
-/
theorem eff_of_io {Rt : Retries rt} {again : MachineData → Prop} (h : IoPost Rt S' σ G again m m1) :
    ∃ σ', Eff rt S' σ σ' G [] [] m m1 ∧ (again m1 → ∀ n, Rt.Left σ m.dmem n → ∃ n' < n, Rt.Left σ' m1.dmem n') := by
  obtain ⟨⟨σ', h1, h2, h3, h4, h6⟩, h5⟩ := h
  exact ⟨σ', ⟨rtPost_mono h1 (fun _ h ↦ .inl h) fun _ h ↦ h.elim, fun p hp ↦ (h2 p hp).imp id .inl,
    fun R hR ↦ ⟨[], by rw [h3]; exact hR⟩, fun _ hb ↦ (nomatch hb), h4, h5, fun _ h ↦ .inl (h3 ▸ h)⟩, h6⟩

end

/-! ## A walk -/

section
variable [Host] {rt : Runtime} {S F k : Nat} {σ0 σ : RtState} {take L R fds : List Blk} {v : BitVec 64}
  {m0 : MachineData} {pu : List (Reg64 × Nat)} {ex ex' : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk** from a state of the body: `Ys` the walk's own ranges, `lim` its writes, which miss the words `ex'` that
are kept. -/
theorem St.step {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {ys : List Nat}
    {regs : List (Reg64 × Sym)} {lx : List (Label × Nat)} {kx : List Write} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i (iocut F ys regs lx kx) = some lv) (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S)
    {d : Nat} (hC : St rt S σ0 take v R m0 F pu d σ L ex st.data) (j : Nat) (Ys : List Blk)
    (hys : Ys.map (·.2) = ys) (hY : ∀ r ∈ Ys, Rdy S m0 st.data v r) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (ienv F m0 v Ys st.data (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (ienv F m0 v Ys st.data (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) lx)
    (hk : ∀ w ∈ kx, ∀ i < w.n, st.data.dmem.get? ((ienv F m0 v Ys st.data (Host.addrOf (k + j)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (ienv F m0 v Ys st.data (Host.addrOf (k + j)).toBitVec)) i))
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk F [24, 8] lim = true) (hsub : ∀ q ∈ ex', q ∈ ex) (hms : missOk F (kept F pu ex') lim = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf rt S σ0 take v R m0 F pu σ L ex' (ienv F m0 v Ys st.data
      (Host.addrOf (k + j)).toBitVec) st.data lim k lf st' → Eventually (step1 Host.exe) Q st') lv) :
    Eventually (step1 Host.exe) Q st := by
  subst hys
  have hWw := he.ws_win hC.body.kept
  have hR : ∀ r ∈ ioRds ++ Ys, Rdy S m0 st.data v r := fun r hr ↦ (List.mem_append.mp hr).elim
    (fun h ↦ he.rdy hC.body.kept (List.mem_append_left _ h)) (hY r)
  have hwf : (ienv F m0 v Ys st.data (Host.addrOf (k + j)).toBitVec).WFRo := by
    refine wenv_wf he.stk hF (hC.body.stack he.pre he.ok.2.2) (fun r hr ↦ ?_) ?_ fun w hw r hr ↦ ?_
    · exact (List.mem_append.mp hr).elim (hWw r) fun h ↦ (hR r h).1
    · exact List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact he.io.apart,
        List.pairwise_singleton _ _⟩
    · rcases mem_ws hw with rfl | rfl
      · exact (hR r hr).2.1
      · exact (hR r hr).2.2
  refine wstep (Ws := ws v) (Rs := ioRds ++ Ys) (j := j) hp hw hwf hpc hj ?_
    (regionsOk_sizes ((HashSet.fr F m0, F + 8) :: (ws v ++ (ioRds ++ Ys)))) hr
    (allOf_of_forall fun q hq ↦ ?_) (fun w hw ↦ ?_) trivial trivial lim hlim
    fun lf hlf st' h hk' hs ↦ mem_of_allOf cont hlf st' ?_
  · simp only [ws, ioRds, List.length_cons, List.length_nil, List.length_append, List.length_map]
    rw [Nat.add_comm]
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [ioLabs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    · exact mem_of_allOf hl hq
  · exact (List.mem_append.mp hw).elim (fun h ↦ ioKn_ok he hC.body w h) (hk w)
  · obtain ⟨hm, hc, hpc'⟩ := h
    exact ⟨fun d hd ↦ ⟨hC.body.write he.wr hk' hs fun p hp ↦ .inl (he.lim_wr hF hlo hp),
      fr_miss hC.fr he.stk hF hWw hm hs hlo hsub hms hd⟩, hm, hc, hpc',
      fun _ h ↦ hm.sameOutside_within hwf h, hs⟩

/-- **A function's prologue**, by its leaves: it pushes `pu`, and writes nothing below the callee's return address. -/
theorem St.enter {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {ys : List Nat}
    {regs : List (Reg64 × Sym)} {lx : List (Label × Nat)} {kx : List Write} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts 0 (iocut F ys regs lx kx) = some lv) (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S)
    (j : Nat) (Ys : List Blk) (hys : Ys.map (·.2) = ys) (hY : ∀ r ∈ Ys, Rdy S m0 m0 v r) (hj : retsTo j lv = true)
    (hr : AllOf (fun p ↦ m0.regs.get64 p.1 = p.2.eval (ienv F m0 v Ys m0 (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (ienv F m0 v Ys m0 (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) lx)
    (hk : ∀ w ∈ kx, ∀ i < w.n, m0.dmem.get? ((ienv F m0 v Ys m0 (Host.addrOf (k + j)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (ienv F m0 v Ys m0 (Host.addrOf (k + j)).toBitVec)) i))
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    (hlo : limOk F [24, 8] lim = true) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Lf0 rt S σ0 take v R m0 F pu (ienv F m0 v Ys m0 (Host.addrOf (k + j)).toBitVec) lim k
      lf st' → Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + 0)⟩ := by
  subst hys
  have hWw := he.ws_win (m := m0) kept_start
  have hB : Body rt σ0 take (Wr S m0 v) R m0 σ0 take m0 := Body.start he.pre he.live
  have hR : ∀ r ∈ ioRds ++ Ys, Rdy S m0 m0 v r := fun r hr ↦ (List.mem_append.mp hr).elim
    (fun h ↦ he.rdy kept_start (List.mem_append_left _ h)) (hY r)
  refine wstep (st := ⟨m0, Host.addrOf (k + 0)⟩) (Ws := ws v) (Rs := ioRds ++ Ys) (j := j) hp hw
    (wenv_wf he.stk hF (fun _ h ↦ stackOk_mapped he.stk h) (fun r hr ↦ ?_) ?_ fun w hw r hr ↦ ?_) rfl hj ?_
    (regionsOk_sizes ((HashSet.fr F m0, F + 8) :: (ws v ++ (ioRds ++ Ys)))) hr (allOf_of_forall fun q hq ↦ ?_)
    (fun w hw ↦ ?_) trivial trivial lim hlim fun lf hlf st' h hk' hs ↦ mem_of_allOf cont hlf st' ?_
  · exact (List.mem_append.mp hr).elim (hWw r) fun h ↦ (hR r h).1
  · exact List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton] at hr; subst hr; exact he.io.apart,
      List.pairwise_singleton _ _⟩
  · rcases mem_ws hw with rfl | rfl
    · exact (hR r hr).2.1
    · exact (hR r hr).2.2
  · simp only [ws, ioRds, List.length_cons, List.length_nil, List.length_append, List.length_map]
    rw [Nat.add_comm]
  · rcases List.mem_append.mp hq with hq | hq
    · simp only [ioLabs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> rfl
    · exact mem_of_allOf hl hq
  · exact (List.mem_append.mp hw).elim (fun h ↦ ioKn_ok he hB w h) (hk w)
  · obtain ⟨hm, hc, hpc'⟩ := h
    exact ⟨fun d hd hpu ↦ ⟨hB.write he.wr hk' hs fun p hp ↦ .inl (he.lim_wr hF hlo hp),
      Fr.start he.stk hF hWw he.ok.1.2.1 hm hs hlo hd hpu rfl⟩, hm, hc, hpc', hs⟩

/-- A walk's writes leave the runtime's bytes. -/
theorem Lf.own {Ys : List Blk} {ret : BitVec 64} {m : MachineData} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : Lf rt S σ0 take v R m0 F pu σ L ex' (ienv F m0 v Ys m ret) m lim k lf st)
    (he : Ent rt S σ0 take v fds R m0) (hB : Body rt σ0 take (Wr S m0 v) R m0 σ L m) (hF : F ≤ S)
    (hlo : limOk F [24, 8] lim = true) : OwnSame σ m st.data :=
  fun p hp ↦ h.same p fun hq ↦ he.not_own hB (he.lim_wr hF hlo hq) hp

/-- **The frame after a leaf that writes less** than the walk's `lim`. -/
theorem Lf.keep {Ys : List Blk} {ret : BitVec 64} {m : MachineData} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    {d d' : Nat} {ex0 ex1 : List (Nat × BitVec 64)}
    (h : Lf rt S σ0 take v R m0 F pu σ L ex' (ienv F m0 v Ys m ret) m lim k lf st)
    (he : Ent rt S σ0 take v fds R m0) (hC : St rt S σ0 take v R m0 F pu d σ L ex0 m) (hF : F ≤ S)
    (lim' : List (Nat × Nat × Nat)) (hw : writesWithin lf.S lim' = true) (hlo : limOk F [24, 8] lim' = true)
    (hsub : ∀ q ∈ ex1, q ∈ ex0) (hms : missOk F (kept F pu ex1) lim' = true)
    (h1 : lf.S.reg .rsp = some (.ptr 0 (d' : Int))) : St rt S σ0 take v R m0 F pu d' σ L ex1 st.data :=
  ⟨(h.st d' h1).body, fr_miss hC.fr he.stk hF (he.ws_win hC.body.kept) h.hm (h.within lim' hw) hlo hsub hms h1⟩

/-- **The function's return**, giving its blocks. -/
theorem Lf.ret {Ys : List Blk} {ret : BitVec 64} {m : MachineData} {lim : List (Nat × Nat × Nat)} {lf : Leaf} {d : Nat}
    (h : Lf rt S σ0 take v R m0 F pu σ L ex' (ienv F m0 v Ys m ret) m lim k lf st)
    (he : Ent rt S σ0 take v fds R m0) (hfr : Fr F d ex pu [] m0 m)
    (hstop : lf.stop = .ret (.load 0 F 8)) (h1 : lf.S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int)))
    (hpo : poppedOk pu lf.S = true) (hall : ∀ r, calleeSaved r = true → r ∈ pu.map (·.1)) {gv : List Blk}
    (hL : L.Perm gv) : st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      Eff rt S σ0 σ (IoW v) take gv m0 st.data := by
  have hpc := h.pc
  rw [hstop] at hpc
  obtain ⟨g1, g2, g3, g4⟩ := hfr.back h.hm h1 hpo rfl (fun r hr ↦ .inr (hall r hr)) hpc
  exact ⟨g1, g2, (h.st _ h1).body.eff he.live hL (fun _ h ↦ h) g3 g4⟩

/-! ## The calls after a failure -/

/-- **`__errno_location`**: RAX is `errno`'s address; the runtime's bytes and the callee-saved registers are kept. -/
theorem St.errno {S0 : Nat} {e : BitVec 64} (h : St rt S σ0 take v R m0 F pu 0 σ L ex st.data)
    (hc : ErrnoLocationSpec rt S0 e) (he : Ent rt S σ0 take v fds R m0) (hS : F + S0 ≤ S) (h16 : F % 16 = 0) {j : Nat}
    (hpc : st.pc = Kraken.label! "__errno_location" ∧ retOf st.data = Host.addrOf (k + j))
    (hks : (kept F pu ex).all (fun o ↦ decide (8 ≤ o) && decide (o ≤ F)) = true) {p : BitVec 64} {cap len : Nat}
    (hv : VecAt st.data.dmem v p cap len) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + j) → St rt S σ0 take v R m0 F pu 8 σ L ex st'.data →
      reg st'.data .rax = e → ErrnoOwned σ st'.data.dmem e → OwnSame σ st.data st'.data → Saved st.data st'.data →
      VecAt st'.data.dmem v p cap len → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hpre := h.callPre he hS h16
  refine Eventually.bind (Spec.apply (hc σ) hpc.1 hpre) fun st' ⟨g1, g2, g3, g4, g5, g6⟩ ↦ ?_
  have e' := Eff.of_scratch ⟨hpre, ⟨σ.live, .refl _⟩, fun _ h ↦ absurd h not_inBlks_nil⟩ g3.2.2 g3.1 g3.2.1 g6
  refine cont st' (g1.trans hpc.2) (h.call he hS e' g2 (.refl _) (fun _ h ↦ h.elim) (fun _ h ↦ h) hks
    fun _ _ _ _ h ↦ h) g4 g5 (fun q hq ↦ g3.1 q fun hs ↦ ?_) g3.2
    (h.vkeep he hS e' (.refl _) (fun _ _ h ↦ h) hv)
  exact he.not_own h.body (.inl (h.scr he hS hs)) hq

/-- **`is_interrupted`**: AL says whether `errno`, in EDI, is `EINTR`; nothing else changes. -/
theorem St.intr {ki : Nat} (h : St rt S σ0 take v R m0 F pu 0 σ L ex st.data)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (he : Ent rt S σ0 take v fds R m0) (hF : F ≤ S)
    {j : Nat} (hpc : st.pc = Kraken.label! hrkIsInterrupted ∧ retOf st.data = Host.addrOf (k + j))
    {Q : MachineState → Prop} (cont : ∀ st', st'.pc = Host.addrOf (k + j) →
      St rt S σ0 take v R m0 F pu 8 σ L ex st'.data →
      st'.data.dmem = st.data.dmem → Saved st.data st'.data →
      ((reg st'.data .rax).setWidth 8 = 0#8 ↔ (reg st.data .rdi).setWidth 32 ≠ 4#32) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  refine intr_ok hi hpc.1 (stackOk_down (S' := 0) he.stk (h.body.stack he.pre he.ok.2.2) h.rsp0 (by omega)) fun st3 g1 g2 g3 g4 g5 g6 ↦ ?_
  exact cont st3 (g1.trans hpc.2) ⟨h.body.congr g3, ⟨by rw [g2, h.rsp0], fun q hq ↦ by rw [g3]; exact h.fr.saved q hq,
    fun _ h ↦ (nomatch h), g5.trans h.fr.df⟩⟩ g3 ⟨fun r hr ↦ g4 r (fun h ↦ by subst h; cases hr)
      (fun h ↦ by subst h; cases hr), fun q hq ↦ by rw [g3]; exact hq⟩ g6

end

end

end ProverAsm.Runtime.Topo.Read
