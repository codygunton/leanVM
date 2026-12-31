module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.HashSet.Arith
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Model
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashWalks
public import ProverAsm.Heavy
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.RehashWalks

/-!
# `reserve_rehash`: the states of its proof

A table of `b` buckets has its block at `nb`: the entries, the last one first, then the control bytes at `24 b`
(`TabMem`, by offsets from `nb`). The old table is one too (`Ent.oldMem`).

- `Ent`: the entry. `Base`: a state of the body that has not touched the old table: the blocks it holds, its frame,
  whose words `ex` are the spills, and the old table's bytes. `Mid`: a `Base` with the new table, filled so far with
  the strings `l`.
- `walkB`: a walk that writes at most a return address; `Base.keep` and `Mid.of` carry the states over it.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff scratchRet_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Std.MakeHasherClosure0 (code jumpTargets)

@[expose] public section

/-- **A table's block in memory**: the control bytes a group at a bucket reads, and the full buckets' strings. -/
structure TabMem (d : DataMem) (nb : BitVec 64) (b : Nat) (u : SetTab) : Prop where
  ctrlB : ∀ j < b + 15, d.get? (nb + BitVec.ofNat 64 (24 * b + j)) = some (u.ctrl j)
  elems : ∀ i < b, u.Full i → strE d (nb + BitVec.ofNat 64 (24 * (b - 1 - i))) (u.key i) ()

/-- The block of a table of `b` buckets. -/
abbrev tabBlk (nb : BitVec 64) (b : Nat) : Blk := (nb, 25 * b + 16)

/-- A number of buckets: a power of two of at least 4. -/
def Pow (b : Nat) : Prop := ∃ e, b = 2 ^ e ∧ 2 ≤ e

/-- The old table's block. -/
abbrev oldAt (ctrl : BitVec 64) (t : SetTab) : BitVec 64 := ctrl - BitVec.ofNat 64 (24 * (t.mask + 1))

/-- **The entry**: the contract's precondition. -/
structure Ent [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 (setBlk ctrl t) m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 32
  off : ∀ i < 32, ¬ InBlks (setBlk ctrl t) (reg m0 .rdi + BitVec.ofNat 64 i)
  set : SetIn m0.dmem (reg m0 .rdi) ctrl t
  tab : SetOk t
  full : t.growth = 0
  strs : ∀ s ∈ setStrs t, CallerBytes σ0 S m0 s.ptr s.len ∧
    ∀ i < s.len, ¬ InBlks (setBlk ctrl t) (s.ptr + BitVec.ofNat 64 i)
  init : CallerBytes σ0 S m0 (Kraken.label! sipInitLabel).toBitVec 32
  initOff : ∀ i < 32, ¬ InBlks (setBlk ctrl t) ((Kraken.label! sipInitLabel).toBitVec + BitVec.ofNat 64 i)

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p

/-- The pushed registers: every callee-saved one. -/
def pu : List (Reg64 × Nat) := [(.rbx, 80), (.r12, 88), (.r13, 96), (.r14, 104), (.r15, 112), (.rbp, 120)]

/-- **A state of the body**, holding the blocks `L`: `ex` are the frame's spilled words. -/
structure Base [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (d : Nat) (m : MachineData) :
    Prop where
  body : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ L m
  fr : Fr 128 d ex pu [] m0 m
  old : ∀ p, InRange (reg m0 .rdi) 32 p ∨ InBlks (setBlk ctrl t) p → m.dmem.get? p = m0.dmem.get? p

/-- **The new table's block** of `b` buckets at `nb`: room for one more string than the old one holds. -/
structure Room (t : SetTab) (nb : BitVec 64) (b : Nat) : Prop where
  pow : Pow b
  le : b ≤ 2 ^ 59
  cap : t.items + 1 ≤ capOf (b - 1)
  align : nb.toNat % 16 = 0

/-- **A state of the loop**: the new table `u` holds the strings `l`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (ctrl : BitVec 64) (t : SetTab)
    (m0 : MachineData) (σ : RtState) (nb : BitVec 64) (b : Nat) (ex : List (Nat × BitVec 64)) (d : Nat) (u : SetTab)
    (l : List Str) (m : MachineData) : Prop where
  base : Base rt S σ0 R ctrl t m0 σ (tabBlk nb b :: setBlk ctrl t) ex d m
  mem : TabMem m.dmem nb b u
  fill : Filled (b - 1) u l

/-- What the function's run reaches: its return, or a stop. -/
def Goal [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (ctrl : BitVec 64) (t : SetTab) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SetRehashPost rt S σ0 ctrl t m0 st.data) ∨ TopoStop st

/-- A walk's environment, without written ranges. -/
abbrev envB (m0 m : MachineData) (Rs : List Blk) (ret : BitVec 64) : Env := wenv 128 m0 [] Rs m ret

end

public section

/-! ## Addresses -/

theorem add_sub_ofNat {x : BitVec 64} {p q : Nat} (h : q ≤ p) :
    x + BitVec.ofNat 64 p - BitVec.ofNat 64 q = x + BitVec.ofNat 64 (p - q) := by
  have h1 : BitVec.ofNat 64 p = BitVec.ofNat 64 (p - q) + BitVec.ofNat 64 q := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- Bucket `i`, from the block's start. -/
theorem bucket_base {nb : BitVec 64} {b i : Nat} (hi : i < b) :
    bucketAt (nb + BitVec.ofNat 64 (24 * b)) 24 i = nb + BitVec.ofNat 64 (24 * (b - 1 - i)) := by
  unfold bucketAt
  rw [add_sub_ofNat (by omega), show 24 * b - 24 * (i + 1) = 24 * (b - 1 - i) by omega]

theorem Pow.four {b : Nat} (h : Pow b) : ∃ q, b = 4 * q ∧ 0 < q := by
  obtain ⟨e, rfl, he⟩ := h
  refine ⟨2 ^ (e - 2), ?_, Nat.two_pow_pos _⟩
  rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
  congr 1
  omega

theorem Pow.succ {b : Nat} (h : Pow b) : ∃ n, b - 1 + 1 = 2 ^ n :=
  let ⟨e, he, _⟩ := h
  ⟨e, by rw [Nat.sub_add_cancel (he ▸ Nat.one_le_two_pow), he]⟩

/-- **A table's block.** -/
theorem block_pow {c : BitVec 64} {b : Nat} (h : Pow b) :
    HashTable.block 24 c (b - 1) = [(c - BitVec.ofNat 64 (24 * b), 25 * b + 16)] := by
  obtain ⟨q, hq, h0⟩ := h.four
  have h1 : b - 1 + 1 = b := by omega
  have h2 : ctrlOff 24 b = 24 * b := by unfold ctrlOff; omega
  rw [HashTable.block, ite_eq_right (by omega), h1, h2]
  congr 2
  omega

/-! ## A table's block in memory -/

theorem strE_agree {d d' : DataMem} {a : BitVec 64} {k : Str} (h : strE d a k ())
    (hs : ∀ o < 24, d'.get? (a + BitVec.ofNat 64 o) = d.get? (a + BitVec.ofNat 64 o)) : strE d' a k () := by
  obtain ⟨h0, h8, h16, hl⟩ := h
  refine ⟨h0.of_agree fun i hi ↦ hs i (by omega), h8.of_agree fun i hi ↦ ?_, h16.of_agree fun i hi ↦ ?_, hl⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hs _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    exact hs _ (by omega)

theorem TabMem.agree {d d' : DataMem} {nb : BitVec 64} {b : Nat} {u : SetTab} (h : TabMem d nb b u)
    (hs : ∀ o < 25 * b + 16, d'.get? (nb + BitVec.ofNat 64 o) = d.get? (nb + BitVec.ofNat 64 o)) :
    TabMem d' nb b u where
  ctrlB j hj := (hs _ (by omega)).trans (h.ctrlB j hj)
  elems i hi hf := strE_agree (h.elems i hi hf) fun o ho ↦ by
    rw [addr_add]
    exact hs _ (by omega)

/-- **One bucket written**: its control byte and its mirror, its string, and nothing else of the block. -/
theorem TabMem.put {d d' : DataMem} {nb : BitVec 64} {b : Nat} {u : SetTab} (h : TabMem d nb b u) (hs : u.Shape)
    (hm : u.mask + 1 = b) {i : Nat} (hi : i < b) {c : UInt8} {k : Str}
    (hc : ∀ j < b + 15, j = i ∨ j = RawTable.mirrorPos u.mask i →
      d'.get? (nb + BitVec.ofNat 64 (24 * b + j)) = some c)
    (he : strE d' (nb + BitVec.ofNat 64 (24 * (b - 1 - i))) k ())
    (ho : ∀ o < 25 * b + 16, ¬ (24 * (b - 1 - i) ≤ o ∧ o < 24 * (b - 1 - i) + 24) → o ≠ 24 * b + i →
      o ≠ 24 * b + RawTable.mirrorPos u.mask i →
        d'.get? (nb + BitVec.ofNat 64 o) = d.get? (nb + BitVec.ofNat 64 o)) : TabMem d' nb b (put u i k c) where
  ctrlB j hj := by
    show _ = some (if j = i ∨ j = RawTable.mirrorPos u.mask i then c else u.ctrl j)
    by_cases hp : j = i ∨ j = RawTable.mirrorPos u.mask i
    · rw [ite_eq_left hp]
      exact hc j hj hp
    · rw [ite_eq_right hp, ho _ (by omega) (by omega) (by omega) (by omega)]
      exact h.ctrlB j hj
  elems i' hi' hf := by
    show strE d' _ (if i' = i then k else u.key i') ()
    by_cases hii : i' = i
    · rw [ite_eq_left hii, hii]
      exact he
    · rw [ite_eq_right hii]
      have hf' : u.Full i' := by
        have h1 : (Topo.put u i k c).ctrl i' = u.ctrl i' := hs.setCtrl_other (by omega) (by omega) hii c
        unfold RawTable.Full at hf ⊢
        rwa [h1] at hf
      refine strE_agree (h.elems i' hi' hf') fun o ho' ↦ ?_
      rw [addr_add]
      exact ho _ (by omega) (by omega) (by omega) (by omega)

/-! ## The entry -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab}
  {m0 m m1 : MachineData} {R L : List Blk} {ex ex' : List (Nat × BitVec 64)} {d d' : Nat}
  {nb : BitVec 64} {b : Nat} {u : SetTab} {l : List Str} {p : BitVec 64}

theorem Ent.pre (he : Ent rt S σ0 ctrl t m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Ent.wr (he : Ent rt S σ0 ctrl t m0) : WrOk σ0 (setBlk ctrl t) m0 (Wr S m0) := WrOk.of he.ok he.out he.off

/-- An allocated table's buckets. -/
theorem Ent.pow (he : Ent rt S σ0 ctrl t m0) (h0 : t.mask ≠ 0) : Pow (t.mask + 1) := by
  obtain ⟨n, hn⟩ := he.tab.shape.pow2
  have h3 := he.tab.small.resolve_left h0
  refine ⟨n, hn, ?_⟩
  by_contra hc
  have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem Ent.blk (he : Ent rt S σ0 ctrl t m0) (h0 : t.mask ≠ 0) : setBlk ctrl t = [tabBlk (oldAt ctrl t) (t.mask + 1)] :=
  block_pow (he.pow h0)

omit [Kraken.Labels] in
theorem Ent.blk0 (h0 : t.mask = 0) : setBlk ctrl t = [] := by rw [setBlk, HashTable.block, ite_eq_left h0]

theorem Ent.items_eq (he : Ent rt S σ0 ctrl t m0) : t.items = capOf t.mask := by
  have := he.tab.growth
  rw [he.full] at this
  omega

theorem Ent.mask_lt (he : Ent rt S σ0 ctrl t m0) : t.mask < 2 ^ 59 := by
  by_cases h0 : t.mask = 0
  · rw [h0]
    decide
  · obtain ⟨R, hR⟩ := he.ok.2.1
    have hm : tabBlk (oldAt ctrl t) (t.mask + 1) ∈ σ0.live := hR.mem_iff.mpr (List.mem_append_left _ (by
      rw [he.blk h0]
      exact List.mem_singleton_self _))
    have h1 := (he.pre.2.2.1.2.2 _ hm).2.2.2.1
    simp only at h1
    omega

omit [Kraken.Labels] in
theorem ctrl_eq : ctrl = oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1)) := (BitVec.sub_add_cancel _ _).symm

/-- **The old table's block**, by offsets from its start. -/
theorem Ent.oldMem (he : Ent rt S σ0 ctrl t m0) (h0 : t.mask ≠ 0) : TabMem m0.dmem (oldAt ctrl t) (t.mask + 1) t where
  ctrlB j hj := by
    rw [← addr_add, ← ctrl_eq]
    exact (he.set.tab h0).ctrlBytes j (by unfold ctrlLen; omega)
  elems i hi hf := by
    rw [← bucket_base (by omega), ← ctrl_eq]
    exact (he.set.tab h0).elems i (by omega) hf

/-- The header is off the function's stack. -/
theorem hdr_win (he : Ent rt S σ0 ctrl t m0) (hB : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ L m) :
    Win S m0 m (reg m0 .rdi, 32) := caller_win hB he.out.1 he.off (Nat.succ_pos _)

/-! ## States and walks -/

/-- A byte of the header or of a block is off the function's stack. -/
theorem Base.safe (he : Ent rt S σ0 ctrl t m0) (h : Base rt S σ0 R ctrl t m0 σ L ex d m)
    (hp : InRange (reg m0 .rdi) 32 p ∨ InBlks (setBlk ctrl t) p ∨ InBlks L p) : ¬ scratchRet m0 S p := fun hs ↦ by
  rcases hp with hp | hp | hp
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact (he.out.1.2.2 i hi).2 hs
  · exact he.ok.2.2 p hp hs
  · exact zone_off_stack he.pre he.ok.2.2 hs (h.body.zone p hp)

/-- **A state after writes on the stack.** -/
theorem Base.keep (he : Ent rt S σ0 ctrl t m0) (h : Base rt S σ0 R ctrl t m0 σ L ex d m)
    (hB : Body rt σ0 (setBlk ctrl t) (Wr S m0) R m0 σ L m1) (hf : Fr 128 d' ex' pu [] m0 m1)
    (hs : ∀ p, ¬ scratchRet m0 S p → m1.dmem.get? p = m.dmem.get? p) : Base rt S σ0 R ctrl t m0 σ L ex' d' m1 :=
  ⟨hB, hf, fun p hp ↦ (hs p (h.safe he (hp.imp id .inl))).trans (h.old p hp)⟩

/-- The new table is still there. -/
theorem Mid.keep (he : Ent rt S σ0 ctrl t m0) (h : Mid rt S σ0 R ctrl t m0 σ nb b ex d u l m)
    (hB : Base rt S σ0 R ctrl t m0 σ (tabBlk nb b :: setBlk ctrl t) ex' d' m1)
    (hs : ∀ p, ¬ scratchRet m0 S p → m1.dmem.get? p = m.dmem.get? p) :
    Mid rt S σ0 R ctrl t m0 σ nb b ex' d' u l m1 := by
  refine ⟨hB, h.mem.agree fun o ho ↦ hs _ (h.base.safe he (.inr (.inr ?_))), h.fill⟩
  have hl := h.base.body.at_.2.1.2.2 _ (h.base.body.mem_live List.mem_cons_self)
  exact ⟨_, List.mem_cons_self, inRange_at hl.2.1 ho⟩

/-- **A part of a block the function holds**, as a range of a walk. -/
theorem blk_win {a : BitVec 64} {n o k : Nat} (he : Ent rt S σ0 ctrl t m0)
    (h : Base rt S σ0 R ctrl t m0 σ L ex d m) (hb : (a, n) ∈ L) (hk : 0 < k) (ho : o + k ≤ n) :
    Win S m0 m (a + BitVec.ofNat 64 o, k) := by
  have hl := h.body.at_.2.1.2.2 _ (h.body.mem_live hb)
  have h1 := hl.2.1
  unfold NoWrap at h1
  simp only at h1
  refine ⟨hk, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · simp only
    rw [addr_add]
    exact hl.1 _ (by simp only at hi ⊢; omega)
  · unfold NoWrap
    simp only
    have := (a + BitVec.ofNat 64 o).isLt
    have h2 : a.toNat + o < 2 ^ 64 := by omega
    rw [toNat_add_of_lt h2]
    omega
  · simp only at hi ⊢
    rw [addr_add]
    exact h.safe he (.inr (.inr ⟨_, hb, inRange_at hl.2.1 (by simp only; omega)⟩))

end

section
variable [Host] {rt : Runtime} {S k : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab} {m0 : MachineData}
  {R L : List Blk} {ex : List (Nat × BitVec 64)} {st : MachineState}

/-- **A walk that writes at most a return address**, with the ranges `Rs` to read. -/
theorem walkB (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Base rt S σ0 R ctrl t m0 σ L ex 8 st.data) (hex : aboveOk 8 128 ex pu = true) {Rs : List Blk}
    (hRs : ∀ r ∈ Rs, Win S m0 st.data r) {rs : List Nat} (hrs : rs = Rs.map (·.2)) {i j d : Nat}
    {regs : List (Reg64 × Sym)} {labs : List (Label × Nat)} {kn : List Write} {al : List (Sym × Nat × Int)}
    {bd : List (Sym × Nat)} {lv : List Leaf}
    (hw : run code jumpTargets cuts i (cutS [] rs regs labs kn al bd) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true)
    (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 =
      p.2.eval (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec)) regs)
    (hl : AllOf (fun p ↦ (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec).base p.2 =
      (Kraken.Labels.label! p.1).toBitVec) labs)
    (hk : ∀ w ∈ kn, ∀ i < w.n, st.data.dmem.get? ((envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec).base w.r +
      BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec)) i))
    (ha : AllOf (fun p ↦ p.1.eval (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec) =
      (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hb : AllOf (fun p ↦ (p.1.eval (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec)).toNat < p.2) bd)
    (hlim : (lv.all fun lf ↦ writesWithin lf.S [(0, 0, 8)]) = true)
    (hd : (lv.all fun lf ↦ decide (lf.S.reg .rsp = some (.ptr 0 (d : Int)))) = true) {P : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st1, lf.Holds (envB m0 st.data Rs (Host.addrOf (k + j)).toBitVec) k st1 →
      Base rt S σ0 R ctrl t m0 σ L ex d st1.data →
      (∀ p, ¬ scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p) → Eventually (step1 Host.exe) P st1) :
    Eventually (step1 Host.exe) P st := by
  subst hrs
  have hsz : ∀ rs : List Blk, RegionsOk (rs.map (·.2)) rs := fun rs ↦ by
    induction rs with
    | nil => trivial
    | cons r rs ih => exact ⟨rfl, ih⟩
  refine wstep (Ws := []) (Rs := Rs) hp hw (wenv_wf he.pre.1 hS (h.body.stack he.pre he.ok.2.2) hRs .nil fun _ h ↦ nomatch h) hpc hj
    (by rw [List.length_map]; rfl) ⟨rfl, hsz Rs⟩ ⟨h.fr.rsp, hr⟩ hl hk ha hb [(0, 0, 8)] hlim
    fun lf hlf st1 hh hk1 hs ↦ ?_
  have hoff : ∀ p, ¬ scratchRet m0 S p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hs p fun hi ↦ by
    rcases inLim (Ws := []) (b := 8) rfl hi with h1 | ⟨_, h1, _⟩
    · refine hp ?_
      have h2 := he.pre.1.1
      have h3 := he.pre.1.2.1
      rw [fr_toNat he.pre.1 hS] at h1
      rw [scratchRet_iff h2 h3]
      omega
    · exact nomatch h1
  refine cont lf hlf st1 hh (h.keep he ?_ ?_ hoff) hoff
  · exact h.body.leaf (Ws := []) he.wr he.pre.1 hS (fun _ h ↦ nomatch h) hk1 hs (b := 8) rfl (by decide)
      (fun _ h ↦ .inl h) fun _ h ↦ nomatch h
  · exact h.fr.next (Ws := []) he.pre.1 hS (fun _ h ↦ nomatch h) hh.1 hs (b := 8) rfl hex
      (of_decide_eq_true (List.all_eq_true.mp hd lf hlf)) rfl

/-- **The overflow's panic**: a stop. -/
theorem at94 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Base rt S σ0 R ctrl t m0 σ L ex 8 st.data) (hex : aboveOk 8 128 ex pu = true)
    (hpc : st.pc = Host.addrOf (k + 94)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  refine walkB hp he hS h hex (Rs := []) (fun _ h ↦ nomatch h) rfl (j := 99) (d := 0) w94 hpc (by decide +kernel)
    trivial trivial (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh _ _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  exact .done _ (.inr ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", by simp [topoStops], hh.2.2.1⟩)

/-- **A failed allocation**: a stop. -/
theorem at402 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Base rt S σ0 R ctrl t m0 σ L ex 8 st.data) (hex : aboveOk 8 128 ex pu = true)
    (hpc : st.pc = Host.addrOf (k + 402)) : Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  refine walkB hp he hS h hex (Rs := []) (fun _ h ↦ nomatch h) rfl (j := 406) (d := 0) w402 hpc (by decide +kernel)
    trivial trivial (fun _ h ↦ nomatch h) trivial trivial (by decide +kernel) (by decide +kernel)
    fun lf hlf st1 hh _ _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  exact .done _ (.inr ⟨"_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error", by simp [topoStops], hh.2.2.1⟩)

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
