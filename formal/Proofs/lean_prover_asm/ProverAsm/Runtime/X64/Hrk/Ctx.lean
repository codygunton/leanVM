module

public import ProverAsm.Runtime.X64.Hrk.Base
public import ProverAsm.Runtime.X64.Hrk.Walks

/-!
# `hashmap_random_keys`: the state between two walks

`Entry`: the function's precondition. `Body`: a state of its body, from the entry `m0`, with the runtime at `σ`: RSP
and RBP and what the run so far did (`Run`). `Mid`: also the caller's registers and the return address in the frame,
and the statics valid (`RandomStatics`). `envAt` is a walk's environment there and `cut_match` its
state. `Called`: the state at a call the body makes, which has the callee's precondition (`Called.pre`) and gives the
body's state back at its return (`Called.back`).
-/

namespace ProverAsm.Runtime.Hrk.Main

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The frame: 112 bytes below the entry's RSP. -/
abbrev fr (m0 : MachineData) : BitVec 64 := rspOf m0 - 112#64

/-- The regions the walks write: the frame, the statics. -/
def wrs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(fr m0, 120), (la hrkAvail, 1), (la hrkInsecure, 1), (la hrkDevice, 8), (la hrkOsFunctions, 8)]

/-- The regions they only read. -/
def rds [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(gotAddr "getrandom", 8), (gotAddr "__errno_location", 8), (gotAddr "read", 8), (gotAddr "syscall", 8),
    (la hrkOsTable, 24), (la ".LJTI1119_0", 152), (la ".LJTI1119_1", 152)]

/-- The stack below the caller's registers: the body's locals and its callees' stack. -/
def Low (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 48

/-- The function's writes. -/
def Wr [Kraken.Labels] (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ Stat p

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m0 .rbx), (72, reg m0 .r12), (80, reg m0 .r13), (88, reg m0 .r14), (96, reg m0 .r15),
    (104, reg m0 .rbp), (112, (retOf m0).toBitVec)]

/-- **The entry**: the contract's precondition. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop
    extends Base rt S σ0 m0 where
  stat : RandomStatics m0.dmem

/-- **A state of the body**, the runtime at `σ`. -/
structure Body [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop where
  run : Run rt σ0 σ (Wr S m0) m0 m
  rsp : reg m .rsp = fr m0 + 8#64
  rbp : reg m .rbp = fr m0 + 104#64
  df : m.df = false

/-- **A state of the body from which the function can return**: the caller's registers in the frame, the statics
valid. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop extends Body rt S σ0 m0 σ m where
  saved : ∀ q ∈ saves m0, WordAt m.dmem (fr m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat
  stat : RandomStatics m.dmem

/-- The environment of a walk from `m`, `ex` the thread's `errno` where the walk reads it. -/
def envAt [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) (ex : Option (BitVec 64)) : Env :=
  { Env.ofMachine m (wrs m0 ++ (rds ++ ex.toList.map (·, 4))) (fun _ ↦ 0) ret with
    roRegions := List.range' 5 (7 + ex.toList.length) }

/-- **The state at a call the body makes**, from the body's state `m`. -/
structure Called [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (m m1 : MachineData) : Prop where
  run : Run rt σ σ (Low S m0) m m1
  quiet : Quiet σ m m1
  rsp : reg m1 .rsp = fr m0
  rbp : reg m1 .rbp = fr m0 + 104#64
  df : m1.df = false

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ σ' : RtState} {m0 m m1 m2 : MachineData}
  {ret e : BitVec 64} {ex : Option (BitVec 64)}

/-! ## The entry's facts -/

theorem fr_toNat (he : RtPre rt S σ0 m0) (hS : 112 ≤ S) : (fr m0).toNat = (rspOf m0).toNat - 112 :=
  toNat_sub_of_le (S := 112) (Nat.le_trans hS he.1.1)

omit [Kraken.Labels] in
theorem low_scratch (hS : S ≤ (rspOf m0).toNat) {p : BitVec 64} (h : Low S m0 p) : scratch m0 S p := by
  unfold Low at h
  rw [scratch_iff hS]
  omega

/-- The function's writes are on its stack or a static's. -/
theorem Entry.wr (he : Entry rt S σ0 m0) {p : BitVec 64} (h : Wr S m0 p) : scratchRet m0 S p ∨ Stat p := h.imp he.scr id

theorem Entry.wr_map (he : Entry rt S σ0 m0) {p : BitVec 64} (h : Wr S m0 p) : (m0.dmem.get? p).isSome :=
  he.toBase.wr_map (he.wr h)

theorem Entry.wr_own (he : Entry rt S σ0 m0) {p : BitVec 64} (h : Wr S m0 p) : ¬ σ0.own p :=
  he.toBase.wr_own (he.wr h)

theorem Entry.wr_got (he : Entry rt S σ0 m0) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Wr S m0 (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h ↦
  he.toBase.wr_got l hl i hi (he.wr h)

theorem low_wr (he : Entry rt S σ0 m0) {p : BitVec 64} (h : Low S m0 p) : Wr S m0 p :=
  .inl (low_scratch he.rt.1.1 h)

/-- Writes of the low frame leave `OS_FUNCTIONS` as it was. -/
theorem os_low (he : Entry rt S σ0 m0) {d d' : DataMem} (hs : SameOutside d d' (Low S m0)) : OsStep d d' :=
  he.toBase.os_same hs fun _ hp ↦ he.toBase.os_scr (he.scr (low_scratch he.rt.1.1 hp))

theorem rds_reads {r : BitVec 64 × Nat} (hr : r ∈ rds) : r ∈ hrkReads ∨ r = (gotAddr "syscall", 8) := by
  simp only [rds, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact .inr rfl
    | exact .inl (by simp [hrkReads, hrkLibcSyms, hrkImageReads])

/-- A jump table's bytes are data memory. -/
theorem jump_mapped {d : DataMem} {t : Label} {f : Nat → Label} (h : JumpAt d t f) :
    Mapped d (la t) 152 := fun i hi ↦ by
  obtain ⟨v, hv, -⟩ := h (i / 4) (by omega)
  have := hv.1 (i % 4) (Nat.mod_lt _ (by decide))
  rwa [addr_add, Nat.div_add_mod] at this

/-- **A region the walks only read**: not wrapping, data memory at the entry, not the runtime's, no byte of it
written. -/
theorem Entry.read (he : Entry rt S σ0 m0) {r : BitVec 64 × Nat} (hr : r ∈ rds) :
    NoWrap r.1 r.2 ∧ Mapped m0.dmem r.1 r.2 ∧ 0 < r.2 ∧
      ∀ i < r.2, ¬ σ0.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ Wr S m0 (r.1 + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hj0, hj1, -, htab, -⟩ := he.img
  rcases rds_reads hr with hr' | rfl
  case inr =>
    obtain ⟨hn, hw, h⟩ := he.sys
    exact ⟨hn, hw.1, by simp, fun i hi ↦ ⟨(h i hi).1, fun hw ↦ (he.wr hw).elim (h i hi).2.1 (h i hi).2.2, (h i hi).2.1⟩⟩
  refine ⟨(he.reg r (List.mem_append_right _ hr')).1, ?_, ?_, fun i hi ↦ ?_⟩
  · simp only [rds, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he.weak_map
    · exact (he.slots "__errno_location" (by simp [hrkLibcSyms])).1
    · exact (he.slots "read" (by simp [hrkLibcSyms])).1
    · exact he.sys.2.1.1
    · exact htab
    · exact jump_mapped hj0
    · exact jump_mapped hj1
  · simp only [rds, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨h1, h2, h3⟩ := he.read_ok hr' hi
    exact ⟨h1, fun hw ↦ (he.wr hw).elim h2 h3, h2⟩

/-- The statics, as the walks' regions have them. -/
theorem stat_regions {r : BitVec 64 × Nat} : r ∈ (wrs m0).tail ↔ r ∈ hrkWrites := by
  constructor <;> intro h
  · simp only [wrs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [hrkWrites, getrandomStatics, hrkAvail, hrkInsecure, hrkDevice]
  · simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [wrs, hrkAvail, hrkInsecure, hrkDevice]

/-- **The regions the walks write**: not wrapping, data memory at the entry, not the runtime's. -/
theorem Entry.write (he : Entry rt S σ0 m0) (hS : 112 ≤ S) {r : BitVec 64 × Nat} (hr : r ∈ wrs m0) :
    NoWrap r.1 r.2 ∧ Mapped m0.dmem r.1 r.2 ∧ 0 < r.2 ∧ ∀ i < r.2, ¬ σ0.own (r.1 + BitVec.ofNat 64 i) := by
  have h1 := he.rt.1.1
  have h2 := he.rt.1.2.1
  have hf := fr_toNat he.rt hS
  rcases List.mem_cons.mp hr with rfl | hr
  · have hin : ∀ i < 120, scratchRet m0 S (fr m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
      omega
    exact ⟨by unfold NoWrap; simp only; omega, fun i hi ↦ stackOk_mapped he.rt.1 (hin i hi), by simp,
      fun i hi ↦ he.rt.2.2.2.1 _ (hin i hi)⟩
  · have hr' := (stat_regions (m0 := m0)).mp hr
    obtain ⟨hm, hn, h⟩ := he.st r hr'
    refine ⟨hn, hm, ?_, fun i hi ↦ (h i hi).2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp

/-- The written regions are pairwise apart, and apart from the others. -/
theorem Entry.apart (he : Entry rt S σ0 m0) (hS : 112 ≤ S) :
    (wrs m0).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ w ∈ wrs m0, ∀ r ∈ rds, Apart w.1 w.2 r.1 r.2 := by
  have h1 := he.rt.1.1
  have h2 := he.rt.1.2.1
  have hf := fr_toNat he.rt hS
  have hin : ∀ i < 120, scratchRet m0 S (fr m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  have hfn : NoWrap (fr m0) 120 := (he.write hS List.mem_cons_self).1
  -- The frame is apart from a region off the stack.
  have hfr : ∀ q : BitVec 64 × Nat, 0 < q.2 → NoWrap q.1 q.2 →
      (∀ i < q.2, ¬ scratchRet m0 S (q.1 + BitVec.ofNat 64 i)) → Apart (fr m0) 120 q.1 q.2 :=
    fun q h0 hn h ↦ apart_of_off (by decide) h0 hfn hn fun i hi hq ↦ by
      obtain ⟨j, hj, hp⟩ := inRange_off hq
      exact h j hj (hp ▸ hin i hi)
  constructor
  · refine List.Pairwise.cons (fun q hq ↦ ?_) ?_
    · obtain ⟨hn, -, h0, -⟩ := he.write hS (List.mem_cons_of_mem _ hq)
      exact hfr q h0 hn fun i hi ↦ ((he.st q (stat_regions (m0 := m0).mp hq)).2.2 i hi).1
    · have hp := he.wap
      simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies,
        implies_true] at hp
      obtain ⟨⟨hda, hdi, hdo⟩, ⟨hai, hao⟩, hio⟩ := hp
      refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ nomatch h) .nil)))
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact hai
        · exact hda.symm
        · exact hao
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hdi.symm
        · exact hio
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact hdo
  · intro w hw r hr
    obtain ⟨hn, -, h0, h⟩ := he.read hr
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hfr r h0 hn fun i hi ↦ (h i hi).2.2
    · have hw' := (stat_regions (m0 := m0)).mp hw
      obtain ⟨hwn, -, hw0, -⟩ := he.write hS (List.mem_cons_of_mem _ hw)
      refine apart_of_off hw0 h0 hwn hn fun i hi hin ↦ ?_
      obtain ⟨j, hj, hp⟩ := inRange_off hin
      exact (h j hj).2.1 (.inr ⟨w, hw', hp ▸ inRange_at hwn hi⟩)

/-! ## The body's states -/

/-- Bytes the function writes are never the runtime's. -/
theorem Body.wr_own (he : Entry rt S σ0 m0) (hM : Body rt S σ0 m0 σ m) {p : BitVec 64} (h : Wr S m0 p) : ¬ σ.own p :=
  hM.run.not_own (he.wr_map h) (he.wr_own h)

theorem Body.wr_map (he : Entry rt S σ0 m0) (hM : Body rt S σ0 m0 σ m) {p : BitVec 64} (h : Wr S m0 p) :
    (m.dmem.get? p).isSome := hM.run.kept p (he.wr_map h) (he.wr_own h)

/-- A word of a region the function only reads. -/
theorem run_word (he : Entry rt S σ0 m0) (hM : Run rt σ0 σ (Wr S m0) m0 m) {r : BitVec 64 × Nat} (hr : r ∈ rds)
    {o n v : Nat} (ho : o + n ≤ r.2) (h : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  obtain ⟨-, -, -, hr⟩ := he.read hr
  refine hM.word h (fun i hi ↦ ?_) fun i hi ↦ ?_ <;> rw [addr_add]
  · exact (hr (o + i) (by omega)).1
  · exact (hr (o + i) (by omega)).2.1

/-- **A walk's environment is well formed.** -/
theorem run_wf (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Run rt σ0 σ (Wr S m0) m0 m)
    (hex : ∀ a, ex = some a → ErrnoOwned σ m.dmem a) : (envAt m0 m ret ex).WFRo := by
  obtain ⟨hw, hwr⟩ := he.apart hS
  have hown : ∀ w ∈ wrs m0, ∀ i < w.2, ¬ σ.own (w.1 + BitVec.ofNat 64 i) := fun w hw i hi ↦
    let h := he.write hS hw
    hM.not_own (h.2.1 i hi) (h.2.2.2 i hi)
  refine wfRo_split (wrs m0) (rds ++ ex.toList.map (·, 4)) rfl ?_ (fun r hr ↦ ?_) hw fun w hw r hr ↦ ?_
  · show List.range' 5 (7 + ex.toList.length) = _
    rw [List.length_append, List.length_map]
    rfl
  · rcases List.mem_append.mp hr with hr | hr
    · have h := he.write hS hr
      exact ⟨fun i hi ↦ hM.kept _ (h.2.1 i hi) (h.2.2.2 i hi), h.1⟩
    · rcases List.mem_append.mp hr with hr | hr
      · have h := he.read hr
        exact ⟨fun i hi ↦ hM.kept _ (h.2.1 i hi) (h.2.2.2 i hi).1, h.1⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
        have h := hex a (Option.mem_toList.mp ha)
        exact ⟨h.1, h.2.1⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hwr w hw r hr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have h := hex a (Option.mem_toList.mp ha)
      have hw' := he.write hS hw
      refine apart_of_off hw'.2.2.1 (by simp) hw'.1 h.2.1 fun i hi hin ↦ ?_
      obtain ⟨j, hj, hp⟩ := inRange_off hin
      exact hown w hw i hi (hp ▸ h.2.2 j hj)

/-- The read-only words the code calls through, at a state of the body. -/
theorem slots_ok (he : Entry rt S σ0 m0) (hM : Run rt σ0 σ (Wr S m0) m0 m) :
    ∀ w ∈ slots, ∀ i < w.n, m.dmem.get? ((envAt m0 m ret ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envAt m0 m ret ex)) i) := by
  have hs : ∀ l ∈ hrkLibcSyms, (gotAddr l, 8) ∈ rds →
      WordAt m.dmem (gotAddr l + BitVec.ofNat 64 0) 8 (la l).toNat := fun l hl hr ↦
    run_word he hM hr (o := 0) (by simp) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact he.slots l hl)
  intro w hw
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact (hs "__errno_location" (by simp [hrkLibcSyms]) (by simp [rds])).bytes
  · exact (hs "read" (by simp [hrkLibcSyms]) (by simp [rds])).bytes
  · have h : WordAt m.dmem (gotAddr "syscall" + BitVec.ofNat 64 0) 8 (la "syscall").toNat :=
      run_word he hM (r := (gotAddr "syscall", 8)) (by simp [rds]) (o := 0) (by simp) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact he.sys.2.1)
    exact h.bytes
  · exact (run_word he hM (r := (la hrkOsTable, 24)) (by simp [rds]) (o := 16) (by simp) he.os).bytes

/-- **A walk's state holds** at a state of the body with the registers `regs`, the facts `bd` and the words `kn`. -/
theorem run_match (he : Entry rt S σ0 m0) (hM : Run rt σ0 σ (Wr S m0) m0 m) {regs : List (Reg64 × Sym)}
    {bd : List (Sym × Nat)} {kn : List Write}
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envAt m0 m ret ex)) regs)
    (hb : AllOf (fun p ↦ (p.1.eval (envAt m0 m ret ex)).toNat < p.2) bd)
    (hk : ∀ w ∈ kn, ∀ i < w.n, m.dmem.get? ((envAt m0 m ret ex).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (envAt m0 m ret ex)) i)) :
    Match (envAt m0 m ret ex) (cut ex.toList.length regs bd kn) m :=
  { match_ofMachine_ro (m := m) (ro := List.range' 5 (7 + ex.toList.length)) (sregions := sizes ex.toList.length)
      (regions := wrs m0 ++ (rds ++ ex.toList.map (·, 4))) (vars := fun _ ↦ 0) (ret := ret) (labels := labs)
      (by cases ex <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by trivial⟩) hr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ hb (aliases := []) trivial with
    known := fun w hw ↦ (List.mem_append.mp hw).elim (hk w) (slots_ok he hM w) }

theorem env_wf (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Body rt S σ0 m0 σ m)
    (hex : ∀ a, ex = some a → ErrnoOwned σ m.dmem a) : (envAt m0 m ret ex).WFRo := run_wf he hS hM.run hex

/-- RSP and RBP. -/
theorem body_ok (hM : Body rt S σ0 m0 σ m) :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envAt m0 m ret ex)) body :=
  ⟨hM.rsp, hM.rbp, trivial⟩

/-- **A walk's writes to the low frame** are a `Run`, and quiet. -/
theorem run_low (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Body rt S σ0 m0 σ m) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (envAt m0 m ret ex) [(0, 0, 64)])) :
    Run rt σ σ (Low S m0) m m1 ∧ Quiet σ m m1 := by
  have h1 := he.rt.1.1
  have hf := fr_toNat he.rt hS
  have hs' : SameOutside m.dmem m1.dmem (Low S m0) := fun p hp ↦ hs p fun ⟨q, hq, b, sz, hb, h3, h4⟩ ↦ hp (by
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    unfold Low
    simp only at h3 h4
    omega)
  exact ⟨Run.of_writes hM.run.rtAt hk hs' (fun p hp ↦ hM.wr_own he (low_wr he hp))
    (fun p hp ↦ hM.wr_map he (low_wr he hp)) (fun l hl i hi h ↦ he.wr_got l hl i hi (low_wr he h)) (os_low he hs'),
    Quiet.of_same hs' fun p hp ↦ hM.wr_own he (low_wr he hp)⟩

/-- A stretch that writes the low frame only leaves the caller's registers and the statics. -/
theorem Mid.low (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Mid rt S σ0 m0 σ m)
    (hr : Run rt σ σ' (Low S m0) m m1) (h1 : reg m1 .rsp = fr m0 + 8#64) (h2 : reg m1 .rbp = fr m0 + 104#64)
    (h3 : m1.df = false) : Mid rt S σ0 m0 σ' m1 := by
  have h1' := he.rt.1.1
  have h2' := he.rt.1.2.1
  have hf := fr_toNat he.rt hS
  have hst : ∀ (r : BitVec 64 × Nat) (n v : Nat), r ∈ hrkWrites → n ≤ r.2 → WordAt m.dmem r.1 n v →
      WordAt m1.dmem r.1 n v := fun r n v hw hn h ↦
    have hs : ∀ i < n, Stat (r.1 + BitVec.ofNat 64 i) := fun i hi ↦
      ⟨r, hw, inRange_at (he.st r hw).2.1 (by omega)⟩
    hr.word h (fun i hi ↦ hM.wr_own he (.inr (hs i hi))) fun i hi hl ↦
      (he.stat_ok (hs i hi)).2.2 (he.scr (low_scratch h1' hl))
  refine ⟨⟨hM.run.trans (hr.mono fun p hp ↦ low_wr he hp), h1, h2, h3⟩, fun q hq ↦ ?_, ?_⟩
  · have hq1 : 64 ≤ q.1 ∧ q.1 ≤ 112 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : ∀ i < 8, (fr m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 112 + q.1 + i :=
      fun i hi ↦ by rw [addr_add, toNat_add_of_lt (by omega)]; omega
    have hsr : ∀ i < 8, scratchRet m0 S (fr m0 + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [scratchRet_iff h1' h2', ha i hi]
      omega
    refine hr.word (hM.saved q hq) (fun i hi ↦ ?_) fun i hi hl ↦ ?_
    · exact hM.run.not_own (stackOk_mapped he.rt.1 (hsr i hi)) (he.rt.2.2.2.1 _ (hsr i hi))
    · unfold Low at hl
      rw [ha i hi] at hl
      omega
  · obtain ⟨⟨a, ha, h4⟩, ⟨b, hb, h5⟩, h6⟩ := hM.stat
    exact ⟨⟨a, ha, hst (la hrkAvail, 1) 1 a (by simp [hrkWrites, getrandomStatics, hrkAvail]) (by simp) h4⟩,
      ⟨b, hb, hst (la hrkInsecure, 1) 1 b (by simp [hrkWrites, getrandomStatics, hrkInsecure]) (by simp) h5⟩,
      h6.imp (hst (la hrkDevice, 8) 4 _ (by simp [hrkWrites, getrandomStatics, hrkDevice]) (by simp))
        (hst (la hrkDevice, 8) 4 _ (by simp [hrkWrites, getrandomStatics, hrkDevice]) (by simp))⟩

/-- **A call's state**, from its leaf: RSP the frame's base, writes in the low frame. -/
theorem called_of (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Body rt S σ0 m0 σ m) {S1 : SState}
    (hm : Match (envAt m0 m ret ex) S1 m1) (hk : Kept m.dmem m1.dmem)
    (hs : SameOutside m.dmem m1.dmem (InLim (envAt m0 m ret ex) [(0, 0, 64)]))
    (h1 : S1.reg .rsp = some (.ptr 0 0)) (h2 : S1.reg .rbp = some (.ptr 0 104)) : Called rt S σ0 m0 σ m m1 := by
  obtain ⟨hr, hq⟩ := run_low he hS hM hk hs
  exact ⟨hr, hq, (hm.regs .rsp _ h1).trans (BitVec.add_zero _), hm.regs .rbp _ h2, hm.df.trans hM.df⟩

/-- **The callee's precondition.** -/
theorem Called.pre (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hM : Body rt S σ0 m0 σ m)
    (hc : Called rt S σ0 m0 σ m m1) : CallPre rt S0 σ m1 := by
  have h1 := he.rt.1.1
  have h16 := he.img.1
  have hr : rspOf m1 = rspOf m0 - BitVec.ofNat 64 112 := hc.rsp
  refine ⟨(hM.run.trans (hc.run.mono fun p hp ↦ low_wr he hp)).rtPre he.rt hr hS, hc.df, ?_⟩
  rw [hr, toNat_sub_of_le (by omega)]
  omega

/-- The callee's scratch stack is in the low frame. -/
theorem Called.scr (he : Entry rt S σ0 m0) (hS : 112 + S0 ≤ S) (hc : Called rt S σ0 m0 σ m m1) {p : BitVec 64}
    (h : scratch m1 S0 p) : Low S m0 p := by
  have h1 := he.rt.1.1
  have hr : (rspOf m1).toNat = (rspOf m0).toNat - 112 := by
    rw [show rspOf m1 = _ from hc.rsp]
    exact fr_toNat he.rt (by omega)
  rw [scratch_iff (by omega), hr] at h
  unfold Low
  omega

/-- **The callee's return**: the body's state again. -/
theorem Called.back (he : Entry rt S σ0 m0) (hS : 112 ≤ S) (hM : Mid rt S σ0 m0 σ m)
    (hc : Called rt S σ0 m0 σ m m1) (hr : Run rt σ σ' (Low S m0) m1 m2) (hsv : Regs6 m1 m2)
    (hrsp : rspOf m2 = rspOf m1 + 8#64) (hdf : m2.df = false) : Mid rt S σ0 m0 σ' m2 :=
  hM.low he hS (hc.run.trans hr) (hrsp.trans (by rw [show rspOf m1 = _ from hc.rsp]))
    ((hsv .rbp rfl).trans hc.rbp) hdf

end

end

end ProverAsm.Runtime.Hrk.Main
