module

public import ProverAsm.Commit.X64.Rows.Pre
public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.PoolCarry
public import Bridge.ProverAsm.Statement.Whir.Layout
import ProverAsm.Bus.X64.Kit
import ProverAsm.Commit.X64.CommitRegions
import ProverAsm.Commit.X64.Ood.Entry.Quiet
import ProverAsm.Heavy

/-!
# A call that writes its stack argument and its return address only

`CallIn m m1`: `m1` is the state at the entry of a callee with `S` bytes of stack, called from `m`. Memory is as at `m`
off the `S + 8` bytes below RSP and the 8 bytes at RSP, which hold the callee's stack argument. What lies off these bytes is as
it was: the buffers (`CallIn.agree`), the pool (`CallIn.poolReady`), the read-only data, and the encoded words.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (TablesAt TableAt tableRegions RodataSafe vtableRegions dispatchVtables tlsIndexRegions TlsIndexAt)
open ProverAsm.Commit.X64.RunLayers (Agree)
open LeanVM.Parameters

public section

/-- **The entry of a callee**, called from `m`. -/
structure CallIn (m m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m - 8#64
  df : m1.df = m.df
  kept : Kept m.dmem m1.dmem
  same : SameOutside m.dmem m1.dmem (InRange (rspOf m - 8#64) 16)

section
variable {S : Nat} {m m1 : MachineData} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}

/-- The 16 bytes that the call writes are on the caller's stack. -/
theorem written_stack {q : BitVec 64} (h : InRange (rspOf m - 8#64) 16 q) : scratchRet m (S + 8) q := by
  unfold scratchRet InRange at *
  rw [show q - (rspOf m - BitVec.ofNat 64 (S + 8)) = (q - (rspOf m - 8#64)) + BitVec.ofNat 64 S by
    rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Memory off the caller's stack is as it was. -/
theorem CallIn.keep (c : CallIn m m1) (q : BitVec 64) (h : ¬ scratchRet m (S + 8) q) : m1.dmem.get? q = m.dmem.get? q :=
  c.same q fun hq => h (written_stack hq)

theorem CallIn.base (c : CallIn m m1) : rspOf m1 - BitVec.ofNat 64 S = rspOf m - BitVec.ofNat 64 (S + 8) := by
  rw [c.rsp, BitVec.ofNat_add]
  bv_omega

/-- The callee's stack is part of the caller's. -/
theorem CallIn.sub (c : CallIn m m1) {q : BitVec 64} (h : scratchRet m1 S q) : scratchRet m (S + 8) q := by
  unfold scratchRet InRange at *
  rw [← c.base]
  omega

theorem CallIn.offStack (c : CallIn m m1) {a : BitVec 64} {n : Nat} (h : OffStack m (S + 8) a n) : OffStack m1 S a n := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rw [c.base]
  unfold Apart at *
  omega

/-- A byte of a region off the caller's stack is not on it. -/
theorem off_not {a : BitVec 64} {n i : Nat} (hS : StackOk m S) (h : OffStack m S a n) (hi : i < n) :
    ¬ scratchRet m S (a + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4, -⟩ := hS
  have h5 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := Fragment.sub_toNat h3
  have h6 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at h1; omega)
  unfold scratchRet
  rw [inRange_iff (by rw [h5]; omega), h5, h6]
  unfold Apart at h2
  rw [h5] at h2
  omega

/-- **A region off the stack is as it was.** -/
theorem CallIn.agree (c : CallIn m m1) (hS : StackOk m (S + 8)) {a : BitVec 64} {n : Nat}
    (h : OffStack m (S + 8) a n) : Agree m.dmem m1.dmem a n := fun _ hi => c.keep _ (off_not hS h hi)

/-- The frame above the stack argument is off the stack. -/
theorem frame_off (hS : StackOk m S) {o n : Nat} (ho : 8 ≤ o) (hn : NoWrap (rspOf m) (o + n)) :
    OffStack m S (frameAt m o) n := by
  obtain ⟨h3, h4, -⟩ := hS
  have h5 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := Fragment.sub_toNat h3
  by_cases h0 : (rspOf m).toNat + o < 2 ^ 64
  · have h6 : (frameAt m o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ h0
    unfold OffStack NoWrap Apart at *
    rw [h5, h6]
    omega
  · have hn' : n = 0 := by unfold NoWrap at hn; omega
    subst hn'
    have h7 : (rspOf m).toNat + o = 2 ^ 64 := by unfold NoWrap at hn; omega
    have h6 : (frameAt m o).toNat = 0 := by
      show (rspOf m + BitVec.ofNat 64 o).toNat = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega
    unfold OffStack NoWrap Apart
    rw [h5, h6]
    omega

theorem not_scratch_frame (hS : StackOk m S) {o i n : Nat} (ho : 8 ≤ o) (hn : NoWrap (rspOf m) (o + n)) (hi : i < n) :
    ¬ scratchRet m S (frameAt m o + BitVec.ofNat 64 i) := off_not hS (frame_off hS ho hn) hi

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {m m1 : MachineData} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches}

omit [Kraken.Labels] in
/-- No live block changes. -/
theorem CallIn.liveApart (c : CallIn m m1) (h : LiveApart σ m.dmem) : LiveApart σ m1.dmem :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => c.kept _ ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

/-- The runtime's precondition at the callee's entry. -/
theorem CallIn.rtPre (c : CallIn m m1) (h : RtPre rt (S + 8) σ m) : RtPre rt S σ m1 := by
  obtain ⟨⟨h1, h2, h3⟩, hinv, hla, hsc, hg, hgo⟩ := h
  have h8 : (rspOf m1).toNat = (rspOf m).toNat - 8 := by rw [c.rsp]; bv_omega
  refine ⟨⟨by omega, by omega, fun i hi => ?_⟩, rt.inv_frame σ _ _ hinv fun p hp => c.keep p fun hs => hsc p hs hp,
    c.liveApart hla, fun p hp => hsc p (c.sub hp),
    ⟨fun l hl => ⟨(hg.1 l hl).1.of_agree fun i hi => c.keep _ (hgo l hl i hi), (hg.1 l hl).2⟩, hg.2⟩,
    fun l hl i hi h => hgo l hl i hi (c.sub h)⟩
  rw [c.base]
  exact c.kept _ (h3 i (by omega))

/-- The memory that a dispatch reads and its threads use is off the caller's stack. -/
theorem shared_off {rs ro : List (BitVec 64 × Nat)} (h : SharedApart σ S pool wp T cell sc rs m ro) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) : ¬ scratchRet m S q :=
  (h.2.2.2.1 q hq).1

variable {rs ro : List (BitVec 64 × Nat)}

/-- **The workers' array is as it was.** -/
theorem CallIn.array (c : CallIn m m1) (hA : SharedApart σ (S + 8) pool wp T cell sc rs m ro) (hT : 2 ≤ T) (q : BitVec 64)
    (hq : InRange wp (workerBytes * T) q) : m1.dmem.get? q = m.dmem.get? q :=
  c.keep q (shared_off hA (.inl (.inl ⟨hT, .inr (.inl hq)⟩)))

/-- **The pool's memory is the same.** -/
theorem CallIn.poolMem (c : CallIn m m1) (hA : SharedApart σ (S + 8) pool wp T cell sc rs m ro) {q : BitVec 64} :
    PoolMem pool wp T m1.dmem q ↔ PoolMem pool wp T m.dmem q :=
  ProverX64V3Clmul.Runtime.poolMem_congr_of (c.array hA) q

/-- **What a dispatch reads and its threads use is the same.** -/
theorem CallIn.shared (c : CallIn m m1) (hA : SharedApart σ (S + 8) pool wp T cell sc rs m ro) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m1.dmem q ∨ WorkerMem σ wp T sc.tbs m1.dmem q) :
    DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q := by
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | hq
  · exact .inl (hq.imp_left (c.poolMem hA).mp)
  · refine .inr (.inl ⟨i, hi, .inl ⟨hT, h0, ?_, ?_⟩⟩)
    · exact ho.of_agree fun j hj => (c.array hA hT _ (entry_inRange hi (by unfold workerOnce workerBytes; omega))).symm
    · rwa [show threadOf m.dmem wp i = threadOf m1.dmem wp i from congrArg _ (wordOf_congr fun j hj =>
        (c.array hA hT _ (entry_inRange (o := 0) hi (by unfold workerBytes; omega))).symm)]
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · exact .inr (.inr hq)

/-- **The pool is ready at the callee's entry.** -/
theorem CallIn.poolReady (c : CallIn m m1) (hA : SharedApart σ (S + 8) pool wp T cell sc rs m ro)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hla : LiveApart σ m.dmem)
    (hsc : ∀ p, InRegions (sc.regions T) p → ¬ scratchRet m (S + 8) p) : PoolReady σ T pool wp cell sc m1.dmem := by
  refine PoolReady.of_agree hP ⟨rfl, rfl⟩ (c.liveApart hla) (fun q _ => c.kept q) (fun q hq _ => c.keep (S := S) q ?_)
    (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) fun q hq => c.keep (S := S) q ?_
  · rcases hq with hq | ⟨i, hi, hq⟩
    · exact shared_off hA (.inl hq)
    · exact hsc q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  · obtain ⟨i, _, hi, hq⟩ := hq
    exact shared_off hA (.inr (.inl ⟨i, hi, .inr hq⟩))

theorem CallIn.sharedApart (c : CallIn m m1) (hA : SharedApart σ (S + 8) pool wp T cell sc rs m ro) :
    SharedApart σ S pool wp T cell sc rs m1 ro := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hA
  refine ⟨fun q hq => h1 q ((c.poolMem hA).mp hq), h2, h3, fun q hq => ?_, fun hT q hq => ?_,
    h6.of_agree (fun _ q _ => c.kept q) fun hT q hq => c.keep q (h5 hT q hq).1⟩
  · obtain ⟨a, b⟩ := h4 q (c.shared hA hq)
    exact ⟨fun h => a (c.sub h), b⟩
  · obtain ⟨a, b⟩ := h5 hT q hq
    exact ⟨fun h => a (c.sub h), b⟩

theorem CallIn.rodata (c : CallIn m m1) (hA : SharedApart σ (S + 8) pool wp T cell sc rs m ro)
    {ts : List (BitVec 64 × Nat)} (h : RodataSafe σ pool wp T m.dmem ts) : RodataSafe σ pool wp T m1.dmem ts :=
  fun r hr => ⟨fun i hi => c.kept _ ((h r hr).1 i hi), fun i hi =>
    ⟨((h r hr).2 i hi).1, fun hq => ((h r hr).2 i hi).2 ((c.poolMem hA).mp hq)⟩⟩

theorem CallIn.regionsRo (c : CallIn m m1) {ts : List (BitVec 64 × Nat)} (h : RegionsRo σ m (S + 8) rs ts) :
    RegionsRo σ m1 S rs ts :=
  h.of_entry fun _ hr => let ⟨a, b⟩ := h.entry hr; ⟨c.offStack a, b⟩

theorem CallIn.tables (c : CallIn m m1) (hS : StackOk m (S + 8)) {ts : List (Label × List UInt8)}
    (h : TablesAt m (S + 8) ts) : TablesAt m1 S ts := fun t ht => by
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h t ht
  exact ⟨⟨h1.agree (c.agree hS ⟨h4, h5⟩), h2⟩, fun i hi => c.kept _ (h3 i hi), (c.offStack ⟨h4, h5⟩)⟩

end

/-! ## The encoded words -/

section
variable {d d' : DataMem} {p : BitVec 64} {N s n : Nat} {lane : Nat → Array K} {msg msg' : List K}

theorem wordOf_usize {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : wordOf d a 8 = v :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2

/-- No words, at any address. -/
theorem ksAt_nil (a : BitVec 64) : KsAt d a [] := by
  refine ⟨?_, fun i hi => ?_⟩
  · unfold NoWrap
    rw [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact Nat.le_of_lt a.isLt
  · rw [List.flatMap_nil, List.length_nil] at hi
    exact absurd hi (Nat.not_lt_zero i)

/-- A word that is in both memories is the same number in both. -/
theorem usizeAt_back {a : BitVec 64} {v v' : Nat} (h : UsizeAt d a v') (h' : UsizeAt d' a v') (hv : UsizeAt d' a v) :
    UsizeAt d a v := by
  rwa [(wordOf_usize hv).symm.trans (wordOf_usize h')]

/-- The pointers of the NTT's two buffers depend on its record. -/
theorem nttAt_unique {ev ev' tb tb' : BitVec 64} (h : NttAt d p ev tb N) (h' : NttAt d p ev' tb' N) : ev = ev' ∧ tb = tb' := by
  obtain ⟨⟨⟨_, -, h1, -⟩, -⟩, ⟨_, -, h2, -⟩, -⟩ := h
  obtain ⟨⟨⟨_, -, h3, -⟩, -⟩, ⟨_, -, h4, -⟩, -⟩ := h'
  exact ⟨BitVec.eq_of_toNat_eq ((wordOf_usize h1).symm.trans (wordOf_usize h3)),
    BitVec.eq_of_toNat_eq ((wordOf_usize h2).symm.trans (wordOf_usize h4))⟩

/-- The last bytes of a region are in it. -/
theorem inRange_shift {a q : BitVec 64} {o n : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) : InRange a (o + n) q := by
  unfold InRange at *
  rw [show q - a = (q - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o by bv_omega, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The codeword's buffer, for a tag `0` or `1`. -/
theorem codewordBuf_eq {t l : Nat} {w : BitVec 64} (h0 : UsizeAt d p t) (ht : t ≠ 2) (h1 : UsizeAt d (off p 56) w.toNat)
    (h2 : UsizeAt d (off p 64) l) : CodewordBuf d p = some (w, 8 * l) := by
  unfold CodewordBuf
  rw [wordOf_usize h0, ite_eq_right ht, wordOf_usize h1, wordOf_usize h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The codeword's buffer depends on its record. -/
theorem codewordBuf_agree (h : Agree d d' p codewordBytes) : CodewordBuf d' p = CodewordBuf d p := by
  have w : ∀ o, o + 8 ≤ 72 → wordOf d' (off p o) 8 = wordOf d (off p o) 8 := fun o ho =>
    wordOf_congr fun i hi => (h.shift (o := o) (m := 8) ho) i hi
  have h0 := w 0 (by decide)
  rw [show off p 0 = p from BitVec.add_zero p] at h0
  unfold CodewordBuf
  rw [h0, w 56 (by decide), w 64 (by decide)]

/-- **The codeword where memory agrees on its record and its buffer**, for another message if the tag is not `2`. -/
theorem codewordAt_agree (h : CodewordAt d p N s n lane msg) (hp : Agree d d' p codewordBytes)
    (hb : ∀ r ∈ CodewordBuf d p, Agree d d' r.1 r.2) (hm : UsizeAt d p 2 → msg' = msg) :
    CodewordAt d' p N s n lane msg' := by
  have u : ∀ {o v}, o + 8 ≤ 72 → UsizeAt d (off p o) v → UsizeAt d' (off p o) v := fun ho h => h.agree (hp.shift ho)
  have u0 : ∀ {v}, UsizeAt d p v → UsizeAt d' p v := fun h => h.agree fun i hi => hp i (by show i < 72; omega)
  have vec : ∀ {t w xs}, UsizeAt d p t → t ≠ 2 → VecKAt d (off p 48) w xs → VecKAt d' (off p 48) w xs := by
    intro t w xs h0 ht ⟨hv, hk⟩
    refine ⟨hv.agree (hp.shift (o := 48) (m := 24) (by decide)), hk.1, hk.2.agree ?_⟩
    obtain ⟨cap, -, h8, h16, -⟩ := hv
    have e1 : off (off p 48) 8 = off p 56 := addr_add _ _ _
    have e2 : off (off p 48) 16 = off p 64 := addr_add _ _ _
    rw [e1] at h8
    rw [e2] at h16
    rw [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes]
    exact hb _ (codewordBuf_eq h0 ht h8 h16)
  obtain ⟨h1, h2, h3, deep, maxG, h4, h5, h6, h7, h8⟩ := h
  refine ⟨u (by decide) h1, u (by decide) h2, u (by decide) h3, deep, maxG, u (by decide) h4, u (by decide) h5, h6, h7, ?_⟩
  rcases h8 with ⟨h0, w, hw⟩ | ⟨h0, w, xs, hw, hx⟩ | ⟨h0, nl, hn, hl⟩
  · exact .inl ⟨u0 h0, w, vec h0 (by decide) hw⟩
  · exact .inr (.inl ⟨u0 h0, w, xs, vec h0 (by decide) hw, hx⟩)
  · refine .inr (.inr ⟨u0 h0, nl, u (by decide) hn, ?_⟩)
    rw [hm h0]
    exact hl

end

end

end ProverAsm.Commit.X64.Rows
