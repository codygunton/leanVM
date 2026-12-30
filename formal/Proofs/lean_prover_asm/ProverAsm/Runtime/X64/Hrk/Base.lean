module

public import ProverAsm.Runtime.X64.Hrk.Run

/-!
# What `hashmap_random_keys` and its callees read and write

`Base`: the runtime's precondition at a function's entry with the statics, the words and the tables that
`hashmap_random_keys` and its callees use (its precondition `LeafPre`, but for the values of the statics). It holds at every callee's entry (`Base.step`): the code writes its stack and the statics
only.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- A label's address. -/
abbrev la [Kraken.Labels] (l : Label) : BitVec 64 := (Kraken.label! l).toBitVec

/-- The bytes of the statics the code writes. -/
def Stat [Kraken.Labels] (p : BitVec 64) : Prop := ∃ r ∈ hrkWrites, InRange r.1 r.2 p

/-- **The statics the code writes**: data memory, off the stack and the runtime's memory. -/
def HrkStatics [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- **The entry of `hashmap_random_keys` or of a callee**, the runtime at `σ`, `S` bytes of stack. -/
structure Base [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  st : HrkStatics S σ m
  vt : WordAt m.dmem (la hrkDeviceVtable + 32#64) 8 (la hrkDeviceClosure).toNat
  os : WordAt m.dmem (la hrkOsTable + 16#64) 8 (la hrkIsInterrupted).toNat
  slots : ∀ l ∈ hrkLibcSyms, WordAt m.dmem (gotAddr l) 8 (la l).toNat
  weak : WeakSlot m "getrandom"
  wap : hrkWrites.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
  rap : ∀ w ∈ hrkWrites, ∀ r ∈ hrkReads, Apart w.1 w.2 r.1 r.2
  reg : ∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)
  img : HrkImage m

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {W : BitVec 64 → Prop}

/-- The contract's precondition. -/
theorem Base.of_pre (h : LeafPre rt S σ m) : Base rt S σ m := by
  obtain ⟨h, hdf, ⟨-, h1, h2, h3, h4, h5, h6, h7⟩, hst⟩ := h
  exact ⟨h, hdf, fun r hr ↦ ⟨hst r hr, h6 r (List.mem_append_left _ hr)⟩, h1, h2, h3.1, h3.2, h4, h5, h6, h7⟩

/-- A byte below the entry's RSP is on its stack. -/
theorem Base.scr (he : Base rt S σ m) {p : BitVec 64} (h : scratch m S p) : scratchRet m S p := by
  rw [scratch_iff he.rt.1.1] at h
  rw [scratchRet_iff he.rt.1.1 he.rt.1.2.1]
  omega

/-- The statics' bytes are data memory, not the runtime's, off the stack. -/
theorem Base.stat_ok (he : Base rt S σ m) {p : BitVec 64} (h : Stat p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p := by
  obtain ⟨r, hr, hp⟩ := h
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  obtain ⟨hm, -, h⟩ := he.st r hr
  exact ⟨hm i hi, (h i hi).2, (h i hi).1⟩

/-- **What the code may write**: its stack and the statics. -/
theorem Base.wr_map (he : Base rt S σ m) {p : BitVec 64} (h : scratchRet m S p ∨ Stat p) : (m.dmem.get? p).isSome :=
  h.elim (stackOk_mapped he.rt.1) fun h ↦ (he.stat_ok h).1

theorem Base.wr_own (he : Base rt S σ m) {p : BitVec 64} (h : scratchRet m S p ∨ Stat p) : ¬ σ.own p :=
  h.elim (he.rt.2.2.2.1 p) fun h ↦ (he.stat_ok h).2.1

theorem Base.wr_got (he : Base rt S σ m) : ∀ l ∈ runtimeSyms, ∀ i < 8,
    ¬ (scratchRet m S (gotAddr l + BitVec.ofNat 64 i) ∨ Stat (gotAddr l + BitVec.ofNat 64 i)) := fun l hl i hi h ↦
  h.elim (he.rt.2.2.2.2.2 l hl i hi) fun ⟨r, hr, h⟩ ↦ he.img.2.1 r hr l hl i hi h

/-- A byte of a region the code only reads: not the runtime's, off the stack, not a static's. -/
theorem Base.read_ok (he : Base rt S σ m) {r : BitVec 64 × Nat} (hr : r ∈ hrkReads) {i : Nat} (hi : i < r.2) :
    ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧
      ¬ Stat (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hn, h⟩ := he.reg r (List.mem_append_right _ hr)
  refine ⟨(h i hi).2, (h i hi).1, fun ⟨w, hw, hin⟩ ↦ ?_⟩
  exact not_inRange_of_apart (he.st w hw).2.1 hn (he.rap w hw r hr) hin (inRange_at hn hi)

/-- `getrandom`'s GOT slot is data memory, whatever it holds. -/
theorem Base.weak_map (he : Base rt S σ m) : Mapped m.dmem (gotAddr "getrandom") 8 :=
  Or.elim he.weak (fun h ↦ h.1) fun h ↦ h.1

/-- `OS_FUNCTIONS`' bytes are a static's. -/
theorem os_byte {p : BitVec 64} (h : InRange (la hrkOsFunctions) 8 p) : Stat p := ⟨(la hrkOsFunctions, 8), by simp [hrkWrites], h⟩

/-- No byte of `OS_FUNCTIONS` is on the stack. -/
theorem Base.os_scr (he : Base rt S σ m) {p : BitVec 64} (h : scratchRet m S p) : ¬ InRange (la hrkOsFunctions) 8 p :=
  fun ho ↦ (he.stat_ok (os_byte ho)).2.2 h

/-- No byte of `OS_FUNCTIONS` is one of `DEVICE`. -/
theorem Base.os_dev (he : Base rt S σ m) {p : BitVec 64} (h : InRange (la hrkDevice) 8 p) : ¬ InRange (la hrkOsFunctions) 8 p := by
  have hp := he.wap
  simp only [hrkWrites, getrandomStatics, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hp
  have ha : Apart (la hrkDevice) 8 (la hrkOsFunctions) 8 := hp.1 (la hrkOsFunctions, 8) (.inr (.inr (.inl rfl)))
  exact not_inRange_of_apart (he.st (la hrkDevice, 8) (by simp [hrkWrites, getrandomStatics, hrkDevice])).2.1
    (he.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.1 ha h

/-- **Writes off `OS_FUNCTIONS`** leave it as it was. -/
theorem Base.os_same (he : Base rt S σ m) {d d' : DataMem} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ InRange (la hrkOsFunctions) 8 p) : OsStep d d' := .inl fun i hi ↦
  hs _ fun h ↦ hW _ h (inRange_at (he.st (la hrkOsFunctions, 8) (by simp [hrkWrites])).2.1 hi)

/-- **A callee of the library leaves it as it was**, if what it is given has no byte there. -/
theorem Base.os_post (he : Base rt S σ m) {G : BitVec 64 → Prop} (h : RtPost rt S σ σ' G m m')
    (hG : ∀ p, G p → ¬ InRange (la hrkOsFunctions) 8 p) : OsStep m.dmem m'.dmem := he.os_same h.2.2.2.1 fun p hp ho ↦ by
  have hb := he.stat_ok (os_byte ho)
  rcases hp with hp | hp | hp | hp
  · exact hb.2.1 hp
  · exact hb.2.2 (he.scr hp)
  · exact hG p hp ho
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hb.1 hp

/-- `syscall`'s GOT slot, one of the runtime's: it holds the function, and is as the regions the code only reads. -/
theorem Base.sys (he : Base rt S σ m) : NoWrap (gotAddr "syscall") 8 ∧
    WordAt m.dmem (gotAddr "syscall") 8 (la "syscall").toNat ∧
      ∀ i < 8, ¬ σ.own (gotAddr "syscall" + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (gotAddr "syscall" + BitVec.ofNat 64 i) ∧ ¬ Stat (gotAddr "syscall" + BitVec.ofNat 64 i) := by
  have hl : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hw, hn, ho⟩ := he.rt.2.2.2.2.1.1 "syscall" hl
  exact ⟨hn, hw, fun i hi ↦ ⟨ho i hi, he.rt.2.2.2.2.2 "syscall" hl i hi, fun ⟨r, hr, h⟩ ↦
    he.img.2.1 r hr "syscall" hl i hi h⟩⟩

/-- A run's writes of its stack and the statics: a `Run` from the walk. -/
theorem Base.run_of (he : Base rt S σ m) (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → scratchRet m S p ∨ Stat p) (ho : OsStep m.dmem m'.dmem) : Run rt σ σ W m m' :=
  Run.of_writes ⟨he.rt.2.1, he.rt.2.2.1, he.rt.2.2.2.2.1⟩ hk hs (fun p hp ↦ he.wr_own (hW p hp))
    (fun p hp ↦ he.wr_map (hW p hp)) (fun l hl i hi h ↦ he.wr_got l hl i hi (hW _ h)) ho

/-- A word of a region the code only reads, after a run. -/
theorem Base.word (he : Base rt S σ m) (hr : Run rt σ σ' W m m') (hW : ∀ p, W p → scratchRet m S p ∨ Stat p)
    {r : BitVec 64 × Nat} (hm : r ∈ hrkReads) {o n v : Nat} (ho : o + n ≤ r.2)
    (h : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m'.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  refine hr.word h (fun i hi ↦ ?_) fun i hi hw ↦ ?_
  · rw [addr_add]
    exact (he.read_ok hm (by omega)).1
  · rw [addr_add] at hw
    have := he.read_ok hm (show o + i < r.2 by omega)
    exact (hW _ hw).elim this.2.1 this.2.2

/-- `Base.word` at the region's start. -/
theorem Base.word0 (he : Base rt S σ m) (hr : Run rt σ σ' W m m') (hW : ∀ p, W p → scratchRet m S p ∨ Stat p)
    {r : BitVec 64 × Nat} (hm : r ∈ hrkReads) {n v : Nat} (ho : n ≤ r.2) (h : WordAt m.dmem r.1 n v) :
    WordAt m'.dmem r.1 n v := by
  have h0 : r.1 + BitVec.ofNat 64 0 = r.1 := BitVec.add_zero _
  have := he.word hr hW hm (o := 0) (n := n) (v := v) (by omega) (by rw [h0]; exact h)
  rwa [h0] at this

/-- The constant of the test of the path keeps its value. -/
theorem Base.mask (he : Base rt S σ m) (hr : Run rt σ σ' W m m') (hW : ∀ p, W p → scratchRet m S p ∨ Stat p)
    (h : PathMaskAt m.dmem) : PathMaskAt m'.dmem := fun i hi ↦ by
  obtain ⟨h1, h2, h3⟩ := he.read_ok (r := (la ".LCPI1124_0", 16)) (by simp [hrkReads, hrkImageReads]) hi
  exact (hr.get_eq (he.img.2.2.2.2.2.1 i hi) h1 fun hw ↦ (hW _ hw).elim h2 h3).trans (h i hi)

/-- **A callee's entry**, RSP `j` bytes below, `S'` bytes of stack left. -/
theorem Base.step (he : Base rt S σ m) (hr : Run rt σ σ' W m m') (hW : ∀ p, W p → scratchRet m S p ∨ Stat p)
    {j S' : Nat} (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 j) (hj : j + S' ≤ S) (h16 : j % 16 = 0)
    (hdf : m'.df = false) : Base rt S' σ' m' := by
  have h1 := he.rt.1.1
  have hn : (rspOf m').toNat = (rspOf m).toNat - j := by rw [hrsp, toNat_sub_of_le (by omega)]
  have hsc : ∀ p, scratchRet m' S' p → scratchRet m S p := fun p ↦ scratchRet_down he.rt.1 hrsp hj
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := he.img
  have im : ∀ r ∈ hrkImageReads, r ∈ hrkReads := fun r hr ↦ List.mem_append_right _ hr
  have jt : ∀ {t : Label} {f : Nat → Label}, (la t, 152) ∈ hrkImageReads → JumpAt m.dmem t f →
      JumpAt m'.dmem t f := fun hm h i hi ↦
    let ⟨v, hv, he'⟩ := h i hi
    ⟨v, he.word hr hW (im _ hm) (by simp only; omega) hv, he'⟩
  refine ⟨hr.rtPre he.rt hrsp hj, hdf, fun r hm ↦ ?_, ?_, ?_, fun l hl ↦ ?_, ?_, he.wap, he.rap, fun r hm ↦ ?_,
    by omega, i2, ?_, jt (by simp [hrkImageReads]) i4, jt (by simp [hrkImageReads]) i5, fun i hi ↦ hr.kept _ (i6 i hi) ?_,
    fun i hi ↦ hr.kept _ (i7 i hi) ?_, i8⟩
  · obtain ⟨hm1, hn1, h⟩ := he.st r hm
    exact ⟨fun i hi ↦ hr.kept _ (hm1 i hi) (h i hi).2, hn1, fun i hi ↦
      ⟨fun hs ↦ (h i hi).1 (hsc _ hs), hr.not_own (hm1 i hi) (h i hi).2⟩⟩
  · exact he.word0 hr hW (r := (la hrkDeviceVtable + 32#64, 8)) (by simp [hrkReads]) (by simp) he.vt
  · exact he.word hr hW (r := (la hrkOsTable, 24)) (o := 16) (by simp [hrkReads]) (by simp) he.os
  · exact he.word0 hr hW (r := (gotAddr l, 8)) (by
      simp only [hrkReads, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨l, .inl hl, rfl⟩)) (by simp) (he.slots l hl)
  · have hg : (gotAddr "getrandom", 8) ∈ hrkReads := by simp [hrkReads, hrkLibcSyms]
    exact Or.imp (fun h ↦ he.word0 hr hW hg (Nat.le_refl _) h) (fun h ↦ he.word0 hr hW hg (Nat.le_refl _) h) he.weak
  · obtain ⟨hn1, h⟩ := he.reg r hm
    refine ⟨hn1, fun i hi ↦ ⟨fun hs ↦ (h i hi).1 (hsc _ hs), hr.not_own ?_ (h i hi).2⟩⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (he.st r hm).1 i hi
    · have jm : ∀ {t : Label} {f : Nat → Label}, JumpAt m.dmem t f → Mapped m.dmem (la t) 152 := by
        intro t f h i hi
        obtain ⟨v, hv, -⟩ := h (i / 4) (by omega)
        have := hv.1 (i % 4) (Nat.mod_lt _ (by decide))
        rwa [addr_add, Nat.div_add_mod] at this
      simp only [hrkReads, hrkImageReads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hm
      rcases hm with ((rfl | rfl) | ⟨l, hl, rfl⟩) | (rfl | rfl | rfl | rfl)
      · exact he.vt.1 i hi
      · exact i7 i hi
      · rcases hl with hl | rfl
        · exact (he.slots l hl).1 i hi
        · exact he.weak_map i hi
      · exact i3.1 i hi
      · exact jm i4 i hi
      · exact jm i5 i hi
      · exact i6 i hi
  · exact he.word0 hr hW (r := (gotAddr "open64", 8)) (by simp [hrkReads, hrkImageReads]) (by simp) i3
  · exact (he.read_ok (r := (la ".LCPI1124_0", 16)) (im _ (by simp [hrkImageReads])) hi).1
  · exact (he.read_ok (r := (la hrkOsTable, 24)) (by simp [hrkReads]) hi).1

end

end

end ProverAsm.Runtime.Hrk
