module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Table
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Fold
public import ProverAsm.Runtime.X64.AllocWalk
public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Walks
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The names' `reserve_rehash`: the states of its proof

- `Base`: a state of the body: its frame, whose words `ex` are the spills, and every byte of the caller's as at the entry.
- `New`: what the new block is: `b` buckets at `nb`, off all that the function had. `Mid`: a `Base` with the new table in it.
- `Lp`: the loop's state in the old table's group `G`, its buckets from `n` on still to move. `Cur`: the state while bucket `i` is moved.
  `Got`: its slot is found. `Done`: no bucket is left.
- `goRead`: a walk that writes nothing but a return address.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet.Rehash (Pow block_pow Fulls)
open ProverAsm.Runtime.Hrk (word_written inRange_at apart_of_off inRange_off)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob
open ProverX64V3Clmul.Execute.ExecuteFoldClosure0

@[expose] public section

/-- The pushed registers: every callee-saved one. -/
def pu : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

/-- The old table's block. -/
abbrev oldBlk (ctrl : BitVec 64) (t : Tab) : List (BitVec 64 × Nat) := HashTable.block 24 ctrl t.mask

/-- **The entry**, for all that the proof takes from it: `RehashPre` without the constants, which only the dead rehash in place reads, and
without the stack's alignment. -/
structure Ent [Kraken.Labels] (S : Nat) (N : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (mp : String → Option Nat)
    (R W : BitVec 64 → Prop) (m : MachineData) : Prop where
  stack : StackOk m S
  df : CallRule m
  got : HeapSeen m S
  own : ∀ q, R q ∨ W q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q
  sep : ∀ q, W q → ¬ R q ∧ GotApart q 1
  held : HeldOk S R W m (oldBlk ctrl t)
  tbl : RawTableAtBy 24 (strEntryIn N) m.dmem (reg m .rdi) ctrl t
  rep : t.Rep strFoldHash mp
  full : t.growth = 0
  noDel : NoDeleted t
  few : t.items < 2 ^ 32
  noWrap : NoWrap (reg m .rdi) 32
  wr : ∀ q, InRange (reg m .rdi) 32 q → W q
  names : ∀ q, N q → R q

/-- **A state of the body**: `ex` are the frame's spilled words. -/
structure Base [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (m0 : MachineData)
    (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  frm : Frm S 128 8 ex pu m0 m
  same : ∀ q, AllocRd S R W m0 (oldBlk ctrl t) q → ¬ scratchRet m0 S q → m.dmem.get? q = m0.dmem.get? q

/-- **The new block** of `b` buckets at `nb`: room for one more entry than the old table holds. -/
structure New [Kraken.Labels] (S : Nat) (R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (m0 : MachineData) (nb : BitVec 64)
    (b : Nat) : Prop where
  pow : Pow b
  le : b ≤ 2 ^ 40
  cap : t.items + 1 ≤ capOf (b - 1)
  align : nb.toNat % 16 = 0
  ne : nb ≠ 0
  top : nb.toNat + (25 * b + 16) < 2 ^ 64
  off : ∀ q, InRange nb (25 * b + 16) q → ¬ AllocRd S R W m0 (oldBlk ctrl t) q

/-- **A state with the new table** `u`. -/
structure Mid [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (m0 : MachineData) (nb : BitVec 64)
    (b : Nat) (ex : List (Nat × BitVec 64)) (u : Tab) (m : MachineData) : Prop where
  base : Base S R W ctrl t m0 ex m
  mapped : Mapped m.dmem nb (25 * b + 16)
  mem : TabAt N m.dmem nb b u

/-- The frame's spilled words in the loop. -/
def exD (t : Tab) (m0 : MachineData) (b : Nat) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 t.mask), (16, BitVec.ofNat 64 t.items), (32, BitVec.ofNat 64 (capOf (b - 1))), (40, reg m0 .rdi)]

/-- The registers that the loop does not change. -/
structure Fix (ctrl nb : BitVec 64) (b G : Nat) (m : MachineData) : Prop where
  rdi : reg m .rdi = ctrl
  rsi : reg m .rsi = nb + BitVec.ofNat 64 (24 * b)
  rax : reg m .rax = BitVec.ofNat 64 (b - 1)
  r10 : reg m .r10 = foldK
  r9 : reg m .r9 = BitVec.ofNat 64 (16 * G)
  r11 : reg m .r11 = ctrl + BitVec.ofNat 64 (16 * G)

/-- **The loop's state** in the old table's group `G`: the full buckets from `n` on are left. -/
structure Lp [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (mp : String → Option Nat)
    (m0 : MachineData) (nb : BitVec 64) (b G n : Nat) (u : Tab) (mu : String → Option Nat) (m : MachineData) : Prop where
  mid : Mid S N R W ctrl t m0 nb b (exD t m0 b) u m
  fill : Fill t mp b u mu (next t n)
  hG : 16 * G ≤ t.mask
  left : next t n ≠ []
  fix : Fix ctrl nb b G m
  r14 : reg m .r14 = BitVec.ofNat 64 (next t n).length
  r15 : reg m .r15 = BitVec.ofNat 64 t.mask

/-- **The state while bucket `i` is moved.** -/
structure Cur [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (mp : String → Option Nat)
    (m0 : MachineData) (nb : BitVec 64) (b G i : Nat) (u : Tab) (mu : String → Option Nat) (m : MachineData) : Prop where
  mid : Mid S N R W ctrl t m0 nb b (exD t m0 b) u m
  fill : Fill t mp b u mu (i :: next t (i + 1))
  hG : 16 * G ≤ t.mask
  hi : i ≤ t.mask
  hf : t.Full i
  hGi : 16 * G ≤ i
  fix : Fix ctrl nb b G m
  r13 : reg m .r13 = BitVec.ofNat 64 i
  rbp : (∃ c, Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg m .rbp)) ∧ (reg m .rbp).toNat % 2 ^ 16 ≠ 0 ∧
    16 * G + (UnOp.apply .ctz .W32 (reg m .rbp)).toNat = i
  r14 : reg m .r14 = BitVec.ofNat 64 ((next t (i + 1)).length + 1)

/-- **The state with the slot** `s` of the new table, before the writes: RCX is the control byte, RDX the bucket whose group's bytes the
mirror is among, and the old bucket is no longer in the group's mask. -/
structure Got [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (mp : String → Option Nat)
    (m0 : MachineData) (nb : BitVec 64) (b G i s : Nat) (u : Tab) (mu : String → Option Nat) (m : MachineData) : Prop where
  mid : Mid S N R W ctrl t m0 nb b (exD t m0 b) u m
  fill : Fill t mp b u mu (i :: next t (i + 1))
  hG : 16 * G ≤ t.mask
  hi : i ≤ t.mask
  hf : t.Full i
  slot : u.findInsertSlot (strFoldHash (t.key i)) = some s
  fix : Fix ctrl nb b G m
  r13 : reg m .r13 = BitVec.ofNat 64 i
  rbp : ∃ c, 16 * G + c = i + 1 ∧ c ≤ 16 ∧ Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg m .rbp)
  r14 : reg m .r14 = BitVec.ofNat 64 (next t (i + 1)).length
  r15 : reg m .r15 = BitVec.ofNat 64 t.mask
  r8 : reg m .r8 = BitVec.ofNat 64 s
  rcx : (reg m .rcx).toNat = strFoldHash (t.key i) / 2 ^ 57
  rdx : reg m .rdx = BitVec.ofNat 64 (RawTable.mirrorPos (b - 1) s - 16)

/-- **The state at the end**: the new table holds the map. -/
structure Done [Kraken.Labels] (S : Nat) (N R W : BitVec 64 → Prop) (ctrl : BitVec 64) (t : Tab) (mp : String → Option Nat)
    (m0 : MachineData) (nb : BitVec 64) (b : Nat) (u : Tab) (m : MachineData) : Prop where
  mid : Mid S N R W ctrl t m0 nb b (exD t m0 b) u m
  rep : u.Rep strFoldHash mp
  mask_eq : u.mask = b - 1
  items : u.items = t.items
  total : u.growth + u.items = capOf (b - 1)
  rdi : reg m .rdi = ctrl
  rsi : reg m .rsi = nb + BitVec.ofNat 64 (24 * b)
  rax : reg m .rax = BitVec.ofNat 64 (b - 1)
  r15 : reg m .r15 = BitVec.ofNat 64 t.mask

/-- What the function's walk ends with. -/
abbrev End [Kraken.Labels] (N : BitVec 64 → Prop) (mp : String → Option Nat) (m0 : MachineData) (cs' : List (BitVec 64 × Nat))
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ RehashPost N mp m0 cs' st.data ∧ RetSame m0 st.data

/-- The rest of the walk. -/
abbrev Go [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (N R W : BitVec 64 → Prop) (mp : String → Option Nat) (m0 : MachineData)
    (stop : MachineState → Prop) (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (End N mp m0) k bs st

/-- The environment of a walk that only reads. -/
abbrev envR (m0 m : MachineData) (Rs : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env := wenv 128 m0 [] Rs m ret

end

public section

section
variable [Kraken.Labels] {S : Nat} {N R W : BitVec 64 → Prop} {ctrl nb : BitVec 64} {t u : Tab} {mp mu : String → Option Nat}
  {m0 m m1 : MachineData} {ex ex' : List (Nat × BitVec 64)} {b G n i : Nat} {q : BitVec 64}

/-- `RehashPre` gives such an entry. -/
theorem Ent.of (he : RehashPre S N ctrl t mp R W (oldBlk ctrl t) m0) : Ent S N ctrl t mp R W m0 :=
  ⟨he.fn.stack, (by call_rule he.fn.df), he.fn.got, he.fn.own, he.fn.sep, he.fn.held, he.tbl, he.rep, he.full, he.noDel, he.few, he.noWrap, he.wr, he.names⟩

/-! ## The entry -/

section
variable (he : Ent S N ctrl t mp R W m0)
include he

theorem pre_items : t.items = capOf t.mask := by
  have h1 := he.rep.growth
  have h2 : t.count (some ctrlDeleted) = 0 := he.noDel
  rw [he.full] at h1
  omega

theorem pre_mask_lt : t.mask < 2 ^ 34 := by
  have h1 := pre_items he
  have h2 := he.few
  unfold capOf at h1
  split at h1 <;> omega

/-- An allocated table's buckets. -/
theorem pre_pow (h0 : t.mask ≠ 0) : Pow (t.mask + 1) := by
  obtain ⟨n, hn⟩ := he.rep.pow2
  have h3 := he.rep.small.resolve_left h0
  refine ⟨n, hn, ?_⟩
  by_contra hc
  have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem pre_blk (h0 : t.mask ≠ 0) : oldBlk ctrl t = [tabBlk (oldAt ctrl t) (t.mask + 1)] := block_pow (pre_pow he h0)

theorem pre_held (h0 : t.mask ≠ 0) : oldAt ctrl t ≠ 0 ∧ Mapped m0.dmem (oldAt ctrl t) (25 * (t.mask + 1) + 16) ∧
    NoWrap (oldAt ctrl t) (25 * (t.mask + 1) + 16) ∧
    ∀ q, InRange (oldAt ctrl t) (25 * (t.mask + 1) + 16) q → ¬ AllocRd S R W m0 [] q := by
  have h := he.held.each (tabBlk (oldAt ctrl t) (t.mask + 1)) (by rw [pre_blk he h0]; exact List.mem_singleton_self _)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- A byte of the old table's block. -/
theorem pre_in (h0 : t.mask ≠ 0) (hq : InRange (oldAt ctrl t) (25 * (t.mask + 1) + 16) q) : InWords (oldBlk ctrl t) q :=
  ⟨tabBlk (oldAt ctrl t) (t.mask + 1), by rw [pre_blk he h0]; exact List.mem_singleton_self _, hq⟩

/-- The caller's bytes are off the function's stack. -/
theorem pre_off (hq : R q ∨ W q ∨ HeapGot q ∨ InWords (oldBlk ctrl t) q) : ¬ scratchRet m0 S q := fun hs ↦ by
  rcases hq with hq | hq | ⟨l, hl, hne, hq⟩ | ⟨x, hx, hq⟩
  · exact (he.own q (.inl hq)).2 hs
  · exact (he.own q (.inr hq)).2 hs
  · exact (he.got l hl hne).2.2 q hq hs
  · exact (he.held.each x hx).2.2.2.2.2 q hq (allocRd_stk hs)

theorem pre_hdr {j : Nat} (hj : j < 32) : W (reg m0 .rdi + BitVec.ofNat 64 j) := he.wr _ (inRange_at he.noWrap hj)

/-- A table with a full bucket is allocated. -/
theorem pre_ne (hi : i ≤ t.mask) (hf : t.Full i) : t.mask ≠ 0 := fun h0 ↦ by
  have h1 := (he.rep.empty h0).2.2 i (by omega)
  unfold RawTable.Full at hf
  rw [h1] at hf
  exact absurd hf (by decide)

end

/-! ## States -/

theorem Base.at (he : Ent S N ctrl t mp R W m0) (h : Base S R W ctrl t m0 ex m)
    (hq : R q ∨ W q ∨ HeapGot q ∨ InWords (oldBlk ctrl t) q) : m.dmem.get? q = m0.dmem.get? q :=
  h.same q (hq.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr h))) (pre_off he hq)

/-- The new block is off the function's stack. -/
theorem New.safe (hn : New S R W ctrl t m0 nb b) {o : Nat} (ho : o < 25 * b + 16) :
    ¬ scratchRet m0 S (nb + BitVec.ofNat 64 o) := fun hs ↦
  hn.off _ (inRange_at (by have := hn.top; unfold NoWrap; omega) ho) (allocRd_stk hs)

theorem New.noWrap (hn : New S R W ctrl t m0 nb b) : NoWrap nb (25 * b + 16) := by
  have := hn.top
  unfold NoWrap
  omega

/-- The new block is off the old one. -/
theorem New.apart (hn : New S R W ctrl t m0 nb b) (he : Ent S N ctrl t mp R W m0) (h0 : t.mask ≠ 0) :
    Apart nb (25 * b + 16) (oldAt ctrl t) (25 * (t.mask + 1) + 16) :=
  apart_of_off (by omega) (by omega) hn.noWrap (pre_held he h0).2.2.1 fun i hi hq ↦
    hn.off _ (inRange_at hn.noWrap hi) (.inr (.inr (.inr (.inr (pre_in he h0 hq)))))

/-- **A state after writes on the stack.** -/
theorem Base.keep (h : Base S R W ctrl t m0 ex m) (hf : Frm S 128 8 ex' pu m0 m1)
    (hs : ∀ q, ¬ scratchRet m0 S q → m1.dmem.get? q = m.dmem.get? q) : Base S R W ctrl t m0 ex' m1 :=
  ⟨hf, fun q hq h1 ↦ (hs q h1).trans (h.same q hq h1)⟩

theorem Mid.keep (he : Ent S N ctrl t mp R W m0) (hn : New S R W ctrl t m0 nb b)
    (h : Mid S N R W ctrl t m0 nb b ex u m) (hf : Frm S 128 8 ex' pu m0 m1)
    (hs : ∀ q, ¬ scratchRet m0 S q → m1.dmem.get? q = m.dmem.get? q) : Mid S N R W ctrl t m0 nb b ex' u m1 where
  base := h.base.keep hf hs
  mapped i hi := by
    rw [hs _ (hn.safe hi)]
    exact h.mapped i hi
  mem := h.mem.agree (fun o ho ↦ hs _ (hn.safe ho)) fun q hq ↦ hs q (pre_off he (.inl (he.names q hq)))

/-- The old table is still there. -/
theorem Base.old (he : Ent S N ctrl t mp R W m0) (h : Base S R W ctrl t m0 ex m) (h0 : t.mask ≠ 0) :
    TabAt N m.dmem (oldAt ctrl t) (t.mask + 1) t :=
  (TabAt.of he.tbl).agree (fun _ ho ↦ h.at he (.inr (.inr (.inr (pre_in he h0 (inRange_at (pre_held he h0).2.2.1 ho))))))
    fun q hq ↦ h.at he (.inl (he.names q hq))

/-- **All buckets are moved**: the end's state. -/
theorem Fill.fin (h : Fill t mp b u mu []) (hm : Mid S N R W ctrl t m0 nb b (exD t m0 b) u m) (hdi : reg m .rdi = ctrl)
    (hsi : reg m .rsi = nb + BitVec.ofNat 64 (24 * b)) (hax : reg m .rax = BitVec.ofNat 64 (b - 1)) (h15 : reg m .r15 = BitVec.ofNat 64 t.mask) :
    Done S N R W ctrl t mp m0 nb b u m := by
  have h1 : mu = mp := h.map
  exact ⟨hm, h1 ▸ h.rep, h.mask_eq, h.count, h.total, hdi, hsi, hax, h15⟩

/-! ## Ranges of a walk -/

omit [Kraken.Labels] in
/-- A part of a block, as a range of a walk. -/
theorem rng_part {A : BitVec 64 → Prop} {a : BitVec 64} {n o k : Nat} (hm : Mapped m.dmem a n) (hw : NoWrap a n)
    (hA : ∀ q, InRange a n q → A q) (hs : ∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) (hk : 0 < k) (ho : o + k ≤ n) :
    Rng S m0 m A (a + BitVec.ofNat 64 o, k) := by
  have hin : ∀ i < k, a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := fun i _ ↦ addr_add _ _ _
  have hw' : NoWrap (a + BitVec.ofNat 64 o) k := by
    unfold NoWrap at hw ⊢
    have h1 : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    omega
  refine ⟨⟨hk, fun i hi ↦ ?_, hw', fun i hi ↦ ?_⟩, fun q hq ↦ ?_⟩
  · simp only
    rw [hin i hi]
    exact hm _ (by simp only at hi; omega)
  · simp only
    rw [hin i hi]
    exact hs _ (by simp only at hi; omega)
  · obtain ⟨i, hi, rfl⟩ := inRange_off hq
    simp only at hi ⊢
    rw [hin i hi]
    exact hA _ (inRange_at hw (by omega))

/-- **A part of the old table's block**, to read. -/
theorem Base.oldRng (he : Ent S N ctrl t mp R W m0) (h : Base S R W ctrl t m0 ex m) (h0 : t.mask ≠ 0)
    {o k : Nat} (hk : 0 < k) (ho : o + k ≤ 25 * (t.mask + 1) + 16) :
    Rng S m0 m (AllocRd S R W m0 (tabBlk nb b :: oldBlk ctrl t)) (oldAt ctrl t + BitVec.ofNat 64 o, k) := by
  obtain ⟨-, h1, h2, h3⟩ := pre_held he h0
  have hin : ∀ q, InRange (oldAt ctrl t) (25 * (t.mask + 1) + 16) q → InWords (oldBlk ctrl t) q := fun q ↦ pre_in he h0
  refine rng_part (fun i hi ↦ ?_) h2 (fun q hq ↦ ?_) (fun i hi ↦ pre_off he (.inr (.inr (.inr (hin _ (inRange_at h2 hi)))))) hk ho
  · rw [h.at he (.inr (.inr (.inr (hin _ (inRange_at h2 hi)))))]
    exact h1 i hi
  · obtain ⟨x, hx, hq'⟩ := hin q hq
    exact .inr (.inr (.inr (.inr ⟨x, List.mem_cons_of_mem _ hx, hq'⟩)))

/-- **A part of the new block**, to write. -/
theorem Mid.newWr (hn : New S R W ctrl t m0 nb b) (h : Mid S N R W ctrl t m0 nb b ex u m) {o k : Nat} (hk : 0 < k)
    (ho : o + k ≤ 25 * b + 16) {bs : List (BitVec 64 × Nat)} :
    Rng S m0 m (AllocWr S W m0 (tabBlk nb b :: bs)) (nb + BitVec.ofNat 64 o, k) :=
  rng_part h.mapped hn.noWrap (fun _ hq ↦ .inr (.inr ⟨_, List.mem_cons_self, hq⟩)) (fun _ hi ↦ hn.safe hi) hk ho

/-- A part of the new block, to read. -/
theorem Mid.newRd (hn : New S R W ctrl t m0 nb b) (h : Mid S N R W ctrl t m0 nb b ex u m) {o k : Nat} (hk : 0 < k)
    (ho : o + k ≤ 25 * b + 16) {bs : List (BitVec 64 × Nat)} :
    ∀ r ∈ [(nb + BitVec.ofNat 64 o, k)], Rng S m0 m (AllocRd S R W m0 (tabBlk nb b :: bs)) r := fun r hr ↦ by
  rw [List.mem_singleton] at hr
  subst hr
  exact (h.newWr hn hk ho).mono fun _ ↦ AllocWr.rd

/-- **A part of a name**, to read. -/
theorem Base.nameRng (he : Ent S N ctrl t mp R W m0) (h : Base S R W ctrl t m0 ex m) {p : BitVec 64}
    {n o k : Nat} (hN : ∀ j < n, N (p + BitVec.ofNat 64 j)) (hw : NoWrap p n) (hk : 0 < k) (ho : o + k ≤ n)
    {bs : List (BitVec 64 × Nat)} :
    ∀ r ∈ [(p + BitVec.ofNat 64 o, k)], Rng S m0 m (AllocRd S R W m0 bs) r := fun r hr ↦ by
  rw [List.mem_singleton] at hr
  subst hr
  refine rng_part (n := n) (fun i hi ↦ ?_) hw (fun q hq ↦ ?_) (fun i hi ↦ pre_off he (.inl (he.names _ (hN i hi)))) hk ho
  · rw [h.at he (.inl (he.names _ (hN i hi)))]
    exact (he.own _ (.inl (he.names _ (hN i hi)))).1
  · obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact .inl (he.names _ (hN i hi))

/-! ## The registers of a moved bucket -/

/-- Bucket `i` of the old table, as the code has it. -/
theorem idx_eval {env : Env} {x y : Reg64} {a : BitVec 64} {i : Nat} (hx : env.regs x = a) (hy : env.regs y = -BitVec.ofNat 64 (3 * i)) :
    (idx8 x y).eval env = a - BitVec.ofNat 64 (24 * i) := by
  have h : -BitVec.ofNat 64 (3 * i) * BitVec.ofNat 64 8 = -BitVec.ofNat 64 (24 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat]
    omega
  simp only [idx8, addS, Sym.eval, BinOp.apply, low_W64, ext_W64, hx, hy]
  rw [h, BitVec.sub_eq_add_neg]

/-- The registers that a walk keeps. -/
theorem kept_regs {env : Env} {S1 : SState} (hm : Match env S1 m1) (hv : ∀ r, env.regs r = reg m r) {l : List Reg64}
    (hk : keepsAll l S1 = true) : ∀ r ∈ l, reg m1 r = reg m r := fun r hr ↦
  (hm.regs r (.reg r) (of_decide_eq_true (List.all_eq_true.mp hk r hr))).trans (hv r)

/-- **`Cur` through a walk** that writes nothing off the stack and keeps its registers. -/
theorem Cur.walk (he : Ent S N ctrl t mp R W m0) (hn : New S R W ctrl t m0 nb b)
    (h : Cur S N R W ctrl t mp m0 nb b G i u mu m) (hf : Frm S 128 8 (exD t m0 b) pu m0 m1)
    (hs : ∀ q, ¬ scratchRet m0 S q → m1.dmem.get? q = m.dmem.get? q) {env : Env} {S1 : SState} (hm : Match env S1 m1)
    (hv : ∀ r, env.regs r = reg m r)
    (hk : (keepsAll [.rdi, .rsi, .rax, .r10, .r9, .r11, .r13, .rbp, .r14] S1) = true) :
    Cur S N R W ctrl t mp m0 nb b G i u mu m1 := by
  have e := kept_regs hm hv hk
  exact {
    mid := h.mid.keep he hn hf hs
    fill := h.fill
    hG := h.hG
    hi := h.hi
    hf := h.hf
    hGi := h.hGi
    fix := ⟨(e _ (by simp)).trans h.fix.rdi, (e _ (by simp)).trans h.fix.rsi, (e _ (by simp)).trans h.fix.rax,
      (e _ (by simp)).trans h.fix.r10, (e _ (by simp)).trans h.fix.r9, (e _ (by simp)).trans h.fix.r11⟩
    r13 := (e _ (by simp)).trans h.r13
    rbp := by rw [e .rbp (by simp)]; exact h.rbp
    r14 := (e _ (by simp)).trans h.r14 }

end

/-! ## A walk that only reads -/

section
variable [Host] {rt : Runtime} {S k k' : Nat} {tb : BitVec 64} {N R W : BitVec 64 → Prop} {mp : String → Option Nat}
  {m0 : MachineData} {ex : List (Nat × BitVec 64)} {bs : List (BitVec 64 × Nat)} {stop : MachineState → Prop} {st : MachineState}

/-- **A walk that writes nothing off the stack**, with the ranges `Rs` to read. -/
theorem goRead (hp : NativeRustcX64.Placed code k') (h0 : StackOk m0 S) (hS : 128 ≤ S) (h : Frm S 128 8 ex pu m0 st.data)
    (hex : aboveOk 8 128 ex pu = true) {Rs : List (BitVec 64 × Nat)} (hRs : ∀ r ∈ Rs, Rng S m0 st.data (AllocRd S R W m0 bs) r)
    {rs : List Nat} (hrs : rs = Rs.map (·.2)) {i : Nat} {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write}
    {al : List (Sym × Nat × Int)} {bd : List (Sym × Nat)} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cutS [] rs regs labs kn al bd) = some lv) (hpc : st.pc = Host.addrOf (k' + i))
    (hj : retsTo 0 lv = true)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec) =
      (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec)).toNat < p.2) bd)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S [(0, 0, 8)]) = true)
    (hd : (lv.all fun lf ↦ decide (lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))) = true)
    (cont : ∀ lf ∈ lv, ∀ st1, lf.Holds (envR m0 st.data Rs (Host.addrOf (k' + 0)).toBitVec) k' st1 →
      Frm S 128 8 ex pu m0 st1.data → (∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q) →
      Go rt S tb N R W mp m0 stop k bs st1) : Go rt S tb N R W mp m0 stop k bs st := by
  subst hrs
  have hsz : ∀ rs : List (BitVec 64 × Nat), RegionsOk (rs.map (·.2)) rs := fun rs ↦ by
    induction rs with
    | nil => trivial
    | cons r rs ih => exact ⟨rfl, ih⟩
  refine goWalk (Ws := []) (Rs := Rs) hp hw h0 hS h.stk (fun _ h ↦ nomatch h) hRs .nil (fun _ h ↦ nomatch h) hpc hj
    (by rw [List.length_map]; rfl) ⟨rfl, hsz Rs⟩ ⟨h.fm.rsp, hr⟩ hl hk ha hb [(0, 0, 8)] (b := 8) hlim rfl (by decide)
    fun lf hlf st1 hh hk1 hs hoff ↦ ?_
  exact cont lf hlf st1 hh (h.next (Ws := []) h0 hS (fun _ h ↦ nomatch h) hh.1 hk1 hs (b := 8) rfl hex
    (of_decide_eq_true (List.all_eq_true.mp hd lf hlf))) fun q hq ↦ hoff q hq fun _ h ↦ nomatch h

end

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
